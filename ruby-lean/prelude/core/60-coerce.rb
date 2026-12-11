# frozen_string_literal: true

# ─── The coerce protocol (`rb_num_coerce_bin` and friends) ──────────────────
#
# A numeric operator does not decide "not a number" from the class chain: it asks
# the **argument** to `coerce` itself and re-dispatches the operator on the pair
# that comes back. Three halves of that are observable, and a Lean rule can
# produce none of them:
#
#   * the `coerce` body **runs** — `3 + Money.new(4)` is `7`, and whatever the
#     body printed, printed;
#   * the failure says *why*. Nothing answered `coerce` → "X can't be coerced
#     into Integer"; something answered with the wrong shape → "coerce must
#     return [x, y]", *even for the comparisons*, which are otherwise the
#     forgiving ones;
#   * the pair decides the rest. `["a", 2]` makes `0 + o` raise "no implicit
#     conversion of Integer into String" from `String#+`, and `0 < o` raise
#     "comparison of String with 2 failed" — errors about operands the program
#     never wrote. [V]
#
# `coerceDefer?` sends the operators' non-numeric argument here. The three
# entry points mirror CRuby's three wrappers exactly, because they differ:
# `rb_num_coerce_bin` raises, `rb_num_coerce_relop` raises a *different* error
# naming the original operands, and `rb_num_coerce_cmp` answers nil.
class Object
  # `rb_check_funcall`'s callability rule, one step past L115's: a **user**
  # `respond_to?` is asked first and a false answer is believed without calling
  # anything; otherwise the call happens if the method is defined or a user
  # `method_missing` can serve it — and in that second case a user
  # `respond_to_missing?` gets the same veto. A `respond_to?` that says *true*
  # over a method nobody supplies is not callable either: CRuby calls the
  # default `method_missing`, rescues the `NoMethodError` and reports "not
  # callable", which is what returning false here reproduces [V].
  #
  # Not folded into `__check_convert`: that one answers `nil` for both "nothing
  # answered" and "answered nil", and `do_coerce` raises differently for those.
  def __coercible?(obj)
    return false if obj.__user_defines?(:respond_to?) && !obj.respond_to?(:coerce)
    return true if obj.__coerce_defined?
    return false unless obj.__user_defines?(:method_missing)

    !obj.__user_defines?(:respond_to_missing?) || obj.respond_to_missing?(:coerce, true)
  end

  # CRuby's `do_coerce`. `err` separates the arithmetic operators (raise) from
  # the comparisons (answer "incomparable"), and it moves only the **first**
  # outcome: a non-nil answer of the wrong shape raises either way [V].
  def __do_coerce(other, err)
    unless __coercible?(other)
      __coerce_failed(other) if err
      return nil
    end

    pair = other.send(:coerce, self)
    return nil if pair.nil? && !err
    raise TypeError, "coerce must return [x, y]" unless pair.is_a?(Array) && pair.length == 2

    pair
  end

  # `rb_num_coerce_bin`: coerce, then run the operator on the pair.
  def __coerce_bin(other, op)
    pair = __do_coerce(other, true)
    pair[0].send(op, pair[1])
  end

  # `rb_num_coerce_relop`: "did not coerce" *and* "the coerced comparison
  # answered nil" are the same outcome, an ArgumentError naming the operands the
  # program actually wrote — not the coerced pair.
  def __coerce_relop(other, op)
    pair = __do_coerce(other, false)
    r = pair.nil? ? nil : pair[0].send(op, pair[1])
    __cmp_failed(other) if r.nil?

    r
  end

  # `rb_num_coerce_cmp`: `<=>` never raises for an incomparable operand, and
  # passes the pair's own answer through — including its nil.
  def __coerce_cmp(other)
    pair = __do_coerce(other, false)
    pair.nil? ? nil : (pair[0] <=> pair[1])
  end

  def __coerce_add(other) = __coerce_bin(other, :+)

  def __coerce_sub(other) = __coerce_bin(other, :-)

  def __coerce_mul(other) = __coerce_bin(other, :*)

  def __coerce_div(other) = __coerce_bin(other, :/)

  def __coerce_quo(other) = __coerce_bin(other, :quo)

  def __coerce_mod(other) = __coerce_bin(other, :%)

  def __coerce_pow(other) = __coerce_bin(other, :**)

  def __coerce_divmod(other) = __coerce_bin(other, :divmod)

  def __coerce_lt(other) = __coerce_relop(other, :<)

  def __coerce_gt(other) = __coerce_relop(other, :>)

  def __coerce_le(other) = __coerce_relop(other, :<=)

  def __coerce_ge(other) = __coerce_relop(other, :>=)

  # `Integer#==`/`Float#==` are the exception in this family: they do not coerce
  # at all. `num_equal` hands the comparison to the other object — `rb_equal(y,
  # x)` — and reduces its answer to a boolean, so a user `==` decides `0 == obj`
  # and a truthy `5` becomes `true` [V].
  def __eq_reverse(other)
    (other == self) ? true : false
  end
end

class Regexp
  # `$~` lives in the **frame**, and CRuby's `last_match` is a C function
  # reading its caller's — so this needs the one primitive that says so, without
  # which it would read its own (always-empty) slot.
  def self.last_match(n = nil)
    __match_to_caller
    md = $~
    return md if n.nil?
    return nil if md.nil?

    md[n]
  end
end
