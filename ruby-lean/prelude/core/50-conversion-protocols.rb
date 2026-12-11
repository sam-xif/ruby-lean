# frozen_string_literal: true

# ─── Conversion protocols (`rb_check_funcall`) ──────────────────────────────
#
# `String.try_convert` / `Array.try_convert` and the implicit-conversion sites
# share one rule, and it is subtler than "call it if `respond_to?`":
#
#   * if the class carries a **custom `respond_to?`**, CRuby asks it, and a false
#     answer means "not convertible" without the method ever being called;
#   * otherwise the method is called if it is defined **or if `method_missing`
#     can serve it** — so a `method_missing`-provided `to_ary` converts even
#     though `respond_to?(:to_ary)` is false [V].
#
# Both halves are observable and they disagree, which is why this is written out
# rather than approximated by either one. `__user_defines?` is the only piece
# that needs the machine: "does this object's class chain carry a *user*
# definition of this name" is a fact about the method tables.
class Object
  # The default `<=>`: `0` when the two are `==`, and **nil** otherwise — the nil
  # is what lets `Comparable` degrade to "incomparable" rather than raise from
  # the wrong place. CRuby calls `rb_equal`, so a **user `==` participates**;
  # here that is free, because `==` is an ordinary send. As a builtin it had to
  # gate on a class with a user `==`, which is the same lesson as
  # `try_convert`: a rule that needs to dispatch does not belong in Lean.
  def <=>(other)
    self == other ? 0 : nil
  end
end

module Kernel
  # `rb_check_funcall`'s callability rule, over an arbitrary method name: a
  # **user `respond_to?`** is asked first and a false answer is believed without
  # calling anything; otherwise the call happens if the method is defined or a
  # user `method_missing` can serve it.
  #
  # Split out of `__check_convert` by L133, because the two questions are not the
  # same one: `rb_check_funcall` returns `Qundef` for "not callable" and the
  # method's own answer otherwise, and `rb_convert_type_with_id` distinguishes
  # them — a `to_ary` that *answers nil* raises `can't convert C to Array
  # (C#to_ary gives NilClass)`, where an absent one raises `no implicit
  # conversion`. Collapsing both into `nil` cost the first of those messages.
  def __conv_callable?(obj, meth)
    if obj.__user_defines?(:respond_to?)
      return obj.respond_to?(meth)
    end
    return true if obj.__user_defines?(meth)

    if obj.__user_defines?(:method_missing)
      # A **custom `respond_to_missing?`** is consulted before `method_missing` is
      # entered (`check_funcall_missing` tests `rb_method_basic_definition_p` on it,
      # so the *default* one — which answers false — is deliberately not), and it is
      # asked with `include_private = true` [V]. Missing this clause is what made
      # `Integer(obj)` on an object whose `method_missing` serves `to_int` and whose
      # `respond_to_missing?` names only `to_int` raise from the **`to_str`** probe
      # that runs first.
      return !obj.__user_defines?(:respond_to_missing?) ||
             obj.respond_to_missing?(meth, true)
    end

    false
  end

  # `rb_check_funcall`, for the callers that treat "answered nil" and "nothing
  # answered" alike — which is every conversion but `rb_convert_type_with_id`.
  def __check_convert(obj, meth)
    __conv_callable?(obj, meth) ? obj.send(meth) : nil
  end
end

class String
  def self.try_convert(obj)
    return obj if obj.is_a?(String)

    r = __check_convert(obj, :to_str)
    return nil if r.nil?
    return r if r.is_a?(String)

    raise TypeError, "can't convert " + obj.class.to_s + " to String (" +
                     obj.class.to_s + "#to_str gives " + r.class.to_s + ")"
  end

  # `rb_str_cmp_m` for a non-String operand that could dispatch (the builtins
  # keep every other case; `strCmpDefer?`). `rb_check_string_type` first — so a
  # `to_str`, or a `method_missing` serving one, runs and its String is compared —
  # and only when nothing converts, `rb_invcmp`: the operand's own `<=>` as a
  # **plain** call (`rb_cmp`, not `rb_check_funcall` — no `respond_to?` is asked,
  # and a missing `<=>` raises `NoMethodError`), nil passed through, anything
  # else `rb_cmpint`-ed and negated [V].
  def __str_cmp_slow(other)
    s = String.try_convert(other)
    return self <=> s unless s.nil?

    r = other.__send__(:<=>, self)
    return nil if r.nil?

    if r > 0
      -1
    elsif r < 0
      1
    else
      0
    end
  end

  # `Comparable`'s operators over that `<=>`, with its nil turned into
  # `comparison of String with C failed`.
  def __str_rel_slow(other)
    c = __str_cmp_slow(other)
    __cmp_failed(other) if c.nil?

    c
  end

  def __str_lt_slow(other) = __str_rel_slow(other) < 0

  def __str_gt_slow(other) = __str_rel_slow(other) > 0

  def __str_le_slow(other) = __str_rel_slow(other) <= 0

  def __str_ge_slow(other) = __str_rel_slow(other) >= 0

  def __str_cmp_basic(_other) = __unsupported__("String comparison with a BasicObject operand")
end
