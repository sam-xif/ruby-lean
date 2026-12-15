# frozen_string_literal: true

# ─── Integer ────────────────────────────────────────────────────────────────

class Numeric
  # CRuby mixes Comparable into Numeric, not into Integer/Float — which is also
  # where it lands in `Integer.ancestors` [V].
  include Comparable
end

# Enumerator's suspension machinery is native; these collection methods use
# ordinary Ruby dispatch.
class Enumerator
  include Enumerable
end

class Enumerator::Generator
  include Enumerable
end

class Enumerator
  class Chain < Enumerator
    undef_method :next, :next_values, :peek, :peek_values, :feed

    def initialize(*enums)
      __chain_init(enums)
    end

    def each(*args)
      return __unsupported__("Enumerator::Chain blockless each wrapping") unless block_given?
      __chain_enums.each do |e|
        e.each(*args) { |*values| yield(*values) }
      end
      self
    end

    def size
      total = 0
      __chain_enums.each do |e|
        return nil unless e.respond_to?(:size)
        n = e.size
        return nil if n.nil?
        return n if n.is_a?(Float) && n.infinite?
        return nil unless n.is_a?(Integer)
        total += n
      end
      total
    end

    def inspect
      return "#<#{self.class}: uninitialized>" unless __chain_enums(:initialized?)
      "#<#{self.class}: #{__chain_enums.inspect}>"
    end

    def rewind
      __chain_enums
      __unsupported__("Enumerator::Chain rewind requires visited-iterator state")
    end
  end
end

# Immediate classes undefine new but retain allocate (which raises TypeError).
# Real tombstones preserve singleton inheritance and reflection.
class << Integer
  undef_method :new
end
class << Float
  undef_method :new
end
class << Symbol
  undef_method :new
end
class << NilClass
  undef_method :new
end
class << TrueClass
  undef_method :new
end
class << FalseClass
  undef_method :new
end

# Native frozen fractions have no public allocator. The tombstones also apply
# to subclasses; a program may still explicitly define its own singleton new.
class << Rational
  undef_method :new
  undef_method :allocate
end

class << Complex
  undef_method :new
  undef_method :allocate
  def rect(real, imag = 0)
    __complex_rect(real, imag)
  end
  alias rectangular rect
end

module Kernel
  def self.Rational(*args)
    super(*args)
  end
  def self.Complex(*args)
    super(*args)
  end
end

class Integer
  def upto(n)
    return __unsupported__("Enumerator: Integer#upto without a block") unless block_given?
    i = self
    while i <= n
      yield(i)
      i = i + 1
    end
    self
  end

  def downto(n)
    return __unsupported__("Enumerator: Integer#downto without a block") unless block_given?
    i = self
    while i >= n
      yield(i)
      i = i - 1
    end
    self
  end

  # CRuby's `num_step` (numeric.c:2998) takes `to = nil, by = 1` as optional
  # positional arguments, and also accepts `to:`/`by:` keywords through
  # `num_step_extract_args` (numeric.c:2831). Both missing and `by: nil` mean
  # a step of 1; only an explicit positional nil step is a TypeError. A nil
  # limit is endless. Integer-only; Float/Rational limits and steps use CRuby's
  # float counting loop, which is outside the model and gates.
  def step(*args, **kw)
    return __unsupported__("Enumerator: Integer#step without a block") unless block_given?
    if args.length > 2
      raise ArgumentError, "wrong number of arguments (given " + args.length.to_s + ", expected 0..2)"
    end

    limit = args.length >= 1 ? args[0] : nil
    by = args.length >= 2 ? args[1] : nil
    has_by = args.length >= 2
    kw.keys.each do |k|
      if k == :to
        raise ArgumentError, "to is given twice" if args.length >= 1
        limit = kw[k]
      elsif k == :by
        raise ArgumentError, "step is given twice" if has_by
        by = kw[k]
      else
        return __unsupported__("Integer#step keyword " + k.to_s)
      end
    end
    raise TypeError, "step must be numeric" if has_by && by.nil?
    by = 1 if by.nil?
    raise ArgumentError, "step can't be 0" if by == 0
    return __unsupported__("Integer#step with a non-Integer limit") unless limit.nil? || limit.is_a?(Integer)
    return __unsupported__("Integer#step with a non-Integer step") unless by.is_a?(Integer)

    i = self
    if limit.nil? || by > 0
      while limit.nil? || i <= limit
        yield(i)
        i = i + by
      end
    else
      while i >= limit
        yield(i)
        i = i + by
      end
    end
    self
  end
end

class String
  include Comparable
end

class Symbol
  include Comparable

  # Symbol ordering *is* String ordering of the names [V]. Without this the
  # `include` above was inert and worse than inert: `Comparable#<` found a `nil`
  # `<=>` and raised `ArgumentError: comparison of Symbol with :v failed` where
  # CRuby answers `true` — a **disagreement**, not a gate, and the one the W4b
  # heads turned up first.
  #
  # Only Symbol compares to Symbol; `:k <=> 1` and `:k <=> "k"` are both nil [V],
  # and Comparable turns that nil into the ArgumentError for the operators.
  def <=>(other)
    return nil unless other.is_a?(Symbol)
    to_s <=> other.to_s
  end
end
