# frozen_string_literal: true

# ─── The implicit Array conversion (`rb_check_array_type`) ────────────
#
# Every implicit Array-conversion site in CRuby — `Array#+`, `#concat`,
# `#flatten`, `Kernel#Array`, `puts`, a block's auto-splat, `a, b = obj` — is
# `rb_check_array_type`, which is `rb_check_funcall(:to_ary)`. It **dispatches**,
# so three things the model's payload test could not produce are observable:
#
#   * the `to_ary` body **runs**, including one a `method_missing` serves, and
#     whatever it printed, printed;
#   * an Array answer is *used* — `[1] + Pair.new` is `[1, 7, 8]`;
#   * a non-Array answer names the method: "can't convert C to Array
#     (C#to_ary gives String)" — `to`, not `into`, against the `into` of the
#     nothing-answered case [V].
module Kernel
  # `rb_check_array_type`: nil when nothing answered, so the caller decides what
  # "not an array" means. An Array is itself — a redefined `to_ary` on `Array`
  # is not consulted, as `rb_check_convert_type_with_id` short-circuits on the
  # builtin type [V].
  def __check_array_type(obj)
    return obj if obj.is_a?(Array)

    r = __check_convert(obj, :to_ary)
    return nil if r.nil?
    return r if r.is_a?(Array)

    raise TypeError, "can't convert " + obj.class.to_s + " to Array (" +
                     obj.class.to_s + "#to_ary gives " + r.class.to_s + ")"
  end

  # `rb_to_array_type` (`rb_convert_type_with_id`). **Not** `__check_array_type`
  # with a raise bolted on, and the difference is a message: the check form
  # answers nil for a `to_ary` that returned nil, but this one type-checks the
  # answer *whatever it is*, so `nil` is a mismatch naming `NilClass` and only an
  # **absent** `to_ary` gets `no implicit conversion` [V]. `__conv_desc` names
  # nil/true/false literally there, exactly as Lean's `coerceName` does.
  def __to_array_type(obj)
    return obj if obj.is_a?(Array)

    unless __conv_callable?(obj, :to_ary)
      raise TypeError, "no implicit conversion of " + __conv_desc(obj) + " into Array"
    end

    r = obj.to_ary
    return r if r.is_a?(Array)

    raise TypeError, "can't convert " + obj.class.to_s + " to Array (" +
                     obj.class.to_s + "#to_ary gives " + r.class.to_s + ")"
  end
end

class Array
  def self.try_convert(obj) = __check_array_type(obj)

  # The twins `toAryDefer?` sends `Array#+`/`#concat` to when their argument
  # might answer `to_ary`. Each converts and then re-enters the builtin with a
  # real Array, which cannot defer again.
  def __ary_plus_slow(other) = self + __to_array_type(other)

  def __ary_concat_slow(other) = concat(__to_array_type(other))

  # `rb_ary_flatten` converts **every element** with `rb_check_array_type`, not
  # just the ones that already are Arrays — so an element answering `to_ary` is
  # spliced. Entered only when some element could (`anyToAryDeep`), and only for
  # the depth-less form; `flatten(n)` gates in the builtin.
  def __ary_flatten_slow
    out = []
    each do |e|
      sub = __check_array_type(e)
      if sub.nil?
        out << e
      else
        out.concat(sub.__ary_flatten_slow)
      end
    end
    out
  end
end
