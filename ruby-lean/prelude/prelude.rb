# frozen_string_literal: true

# The **prelude**: the part of Ruby's core library modeled in RubyCore itself
# rather than as Lean primitives. Loaded from H₀ before the program under
# test; `scripts/gen_prelude.rb` desugars this file into `RubyCore/Generated/Prelude.lean`.
# Optional libraries live in features/*.rb and execute on require.
# Pathname stays here: the pinned CRuby 4.0.5 boots pathname.so itself.
#
# Rules for authoring (the ratchet depends on them):
#
# 1. **Stay inside the desugar fragment and the Lean fragment.** Generation fails
#    loudly on the former; the latter shows up as gates at *call* time. `while`,
#    `if`, `yield`, `block_given?`, `def`, `alias`, arithmetic, `Array#[]`/`[]=`/
#    `push`/`length`, `Hash#[]`/`[]=` are all safe.
# 2. **Declare, never guess.** A form this code cannot model faithfully calls
#    `__unsupported__("reason")`, the builtin that returns the engine's
#    Unsupported gate — the RubyCore-level equivalent of `.unsupported` in Lean.
#    Blockless methods not yet connected to the native Enumerator descriptor
#    remain explicit gates.
# 3. **Repr-sensitive methods** (`to_s`, `inspect`, `==`, `eql?`, `message`,
#    `to_str`) require dispatch at their consumers. Purity is per-class,
#    impure builtin receivers dispatch prelude twins, and frozen errors
#    and final observations dispatch too. When adding an override, test
#    ordinary I/O, nested container repr, errors and the final observation;
#    other pure consumers must still defer or gate when they cannot dispatch.
# 4. **A prelude method is the model of the CRuby builtin of that name** — it
#    suppresses the shadow gate for its own name, so fidelity is on this
#    file. Match CRuby exactly, including the empty-receiver and tie cases.
# 5. Optional feature bodies are smaller behavioral models of the upstream
#    source. User definition hooks during require gate unless declaration order
#    and callback behavior match upstream (Forwardable). Keep library origin
#    separate from boot-only preludeMode;
#    the latter must never silently suppress runtime user callbacks.

# ─── BasicObject ────────────────────────────────────────────────────────────

class BasicObject
  # `!=` *is* the negation of `==` in Ruby, so it must **dispatch** `==` — a
  # builtin comparing payloads gets `ma != "a_"` wrong the moment a subclass
  # overrides `==` (test_yjit_115). One definition here covers every class.
  def !=(other)
    !(self == other)
  end
end

# ─── Kernel/Object ──────────────────────────────────────────────────────────

class Object
  def loop
    return __enum_for(:loop, :infinite) unless block_given?
    begin
      while true
        yield
      end
    rescue StopIteration => e
      e.result
    end
  end
  private :loop

  # Object#=== first tests identity in the native primitive (rb_equal).
  # Only unequal identities dispatch ==, whose result is converted to a Boolean.
  def __case_equal(other)
    if self == other
      true
    else
      false
    end
  end

  def tap
    return __unsupported__("Enumerator: Object#tap without a block") unless block_given?
    yield(self)
    self
  end

  # `rb_cmpint`: `self <=> other`, with a nil — "not comparable" — turned into the
  # `ArgumentError: comparison of X with Y failed` that every comparison operator
  # except `==` raises [V]. The message comes from the `__cmp_failed` primitive so
  # that one rule names an operand (`coerceDesc`): the hand-written copy
  # this replaces rendered a **Float argument as "Float"** where CRuby shows
  # `1.5`, which is the kind of drift a second copy buys.
  #
  # On Object rather than in Comparable because `clamp` needs it for its two
  # *arguments*, which need not be Comparable themselves.
  def __cmpint(other)
    c = self <=> other
    __cmp_failed(other) if c.nil?

    c
  end
end

# ─── Comparable ─────────────────────────────────────────────────────────────

module Comparable
  # `==` via `<=>`, which the old global `reprPure` flag made impossible to put
  # here: defining `==` anywhere in the prelude turned pure repr off for the
  # whole program (retired in L103). Its absence was observable — Homebrew's
  # `Version::Token` mixes in Comparable and its specs compare a token to a
  # String, which fell through to `Object#==` (identity) and answered false.
  # A `<=>` of nil means "not comparable", which is `false`, not an error [V];
  # and CRuby swallows a StandardError from `<=>` here rather than propagating.
  def ==(other)
    c = begin
      self <=> other
    rescue StandardError
      nil
    end
    !c.nil? && c.zero?
  end

  # `cmp_between`: two dispatches of `>=`/`<=` on the *receiver*, which is why a
  # numeric receiver reaches its coerce protocol here (`3.between?(coercible, 9)`
  # answers rather than raising).
  def between?(min, max)
    self >= min && self <= max
  end

  # CRuby's `cmp_clamp`, and the order is the interesting part: the **min ≤ max**
  # check happens *first*, so `3.clamp(9, 1)` raises instead of answering 9, and
  # an incomparable pair raises about `min` and `max` rather than about the
  # receiver [V]. Both were wrong here before: this method used to compare with
  # `<`/`>` and skip the check entirely, which L123 turned from a latent bug into
  # a visible one — `3.clamp(coercible, 9)` coerced its way to a `true` and
  # *returned the argument*.
  # A **nil bound means "unbounded on that side"** and is skipped, checks
  # included — `Tok.new(1).clamp(nil, 9)` raises about `Tok` and `9`, not about
  # NilClass. `*bounds` rather than `(min, max = nil)` so that the one-argument
  # Range form stays distinguishable from an explicit nil max: it *gates* (CRuby
  # accepts a Range and this does not model it) instead of being silently read as
  # "no upper bound". A wrong arity gates for the same reason — CRuby's
  # ArgumentError there says `expected 1..2`, which is a message this cannot
  # produce while the Range form is unmodeled.
  def clamp(*bounds)
    return __unsupported__("Comparable#clamp with a Range") if bounds.length == 1
    return __unsupported__("Comparable#clamp arity (CRuby: 1..2)") unless bounds.length == 2

    min = bounds[0]
    max = bounds[1]
    if !min.nil? && !max.nil? && min.__cmpint(max) > 0
      raise ArgumentError, "min argument must be less than or equal to max argument"
    end
    return min if !min.nil? && __cmpint(min) < 0
    return max if !max.nil? && __cmpint(max) > 0

    self
  end

  def <(other) = __cmpint(other) < 0

  def <=(other) = __cmpint(other) <= 0

  def >(other) = __cmpint(other) > 0

  def >=(other) = __cmpint(other) >= 0
end

# ─── Enumerable ─────────────────────────────────────────────────────────────
#
# Everything here is written against `each` alone, so one `each` per collection
# (Array/Hash natively, `Range#each` below, any user class) buys the whole module.
# Early exit uses `return` from inside the block (unwinds to this method's frame)
# or `break` (returns from `each`) — both already modeled (Semantics 04 §4).

module Enumerable
  def to_a
    r = []
    each { |x| r.push(x) }
    r
  end
  alias entries to_a

  def map
    return __unsupported__("Enumerator: Enumerable#map without a block") unless block_given?
    r = []
    each { |x| r.push(yield(x)) }
    r
  end
  alias collect map

  def flat_map
    return __unsupported__("Enumerator: Enumerable#flat_map without a block") unless block_given?
    r = []
    each { |x|
      v = yield(x)
      if v.is_a?(Array)
        i = 0
        while i < v.length
          r.push(v[i])
          i = i + 1
        end
      else
        r.push(v)
      end
    }
    r
  end
  alias collect_concat flat_map

  def select
    return __unsupported__("Enumerator: Enumerable#select without a block") unless block_given?
    r = []
    each { |x| r.push(x) if yield(x) }
    r
  end
  alias filter select
  alias find_all select

  def reject
    return __unsupported__("Enumerator: Enumerable#reject without a block") unless block_given?
    r = []
    each { |x| r.push(x) unless yield(x) }
    r
  end

  def filter_map
    return __unsupported__("Enumerator: Enumerable#filter_map without a block") unless block_given?
    r = []
    each { |x|
      v = yield(x)
      r.push(v) if v
    }
    r
  end

  def find
    return __unsupported__("Enumerator: Enumerable#find without a block") unless block_given?
    each { |x| return x if yield(x) }
    nil
  end
  alias detect find

  def find_index(*a)
    if a.empty?
      return __unsupported__("Enumerator: Enumerable#find_index without a block") unless block_given?
      i = 0
      each { |x|
        return i if yield(x)
        i = i + 1
      }
      nil
    elsif a.length == 1
      target = a[0]
      i = 0
      each { |x|
        return i if x == target
        i = i + 1
      }
      nil
    else
      __unsupported__("Enumerable#find_index arity")
    end
  end
  # `Array#index` with a block is the same search (the blockless forms stay on
  # the builtin; the block form falls through to here).
  alias index find_index

  def all?(*pat)
    return __unsupported__("Enumerable#all? with a pattern argument") unless pat.empty?
    if block_given?
      each { |x| return false unless yield(x) }
    else
      each { |x| return false unless x }
    end
    true
  end

  def any?(*pat)
    return __unsupported__("Enumerable#any? with a pattern argument") unless pat.empty?
    if block_given?
      each { |x| return true if yield(x) }
    else
      each { |x| return true if x }
    end
    false
  end

  def none?(*pat)
    return __unsupported__("Enumerable#none? with a pattern argument") unless pat.empty?
    if block_given?
      each { |x| return false if yield(x) }
    else
      each { |x| return false if x }
    end
    true
  end

  def one?(*pat)
    return __unsupported__("Enumerable#one? with a pattern argument") unless pat.empty?
    n = 0
    if block_given?
      each { |x| n = n + 1 if yield(x) }
    else
      each { |x| n = n + 1 if x }
    end
    n == 1
  end

  def count(*a)
    return __unsupported__("Enumerable#count with an argument") unless a.empty?
    n = 0
    if block_given?
      each { |x| n = n + 1 if yield(x) }
    else
      each { |x| n = n + 1 }
    end
    n
  end

  def sum(*a)
    return __unsupported__("Enumerable#sum arity") if a.length > 1
    acc = 0
    acc = a[0] if a.length == 1
    if block_given?
      each { |x| acc = acc + yield(x) }
    else
      each { |x| acc = acc + x }
    end
    acc
  end

  def each_with_index
    return __unsupported__("Enumerator: Enumerable#each_with_index without a block") unless block_given?
    i = 0
    each { |x|
      yield(x, i)
      i = i + 1
    }
    self
  end

  def each_with_object(memo)
    return __unsupported__("Enumerator: Enumerable#each_with_object without a block") unless block_given?
    each { |x| yield(x, memo) }
    memo
  end

  def group_by
    return __unsupported__("Enumerator: Enumerable#group_by without a block") unless block_given?
    h = {}
    each { |x|
      k = yield(x)
      if h.key?(k)
        h[k].push(x)
      else
        h[k] = [x]
      end
    }
    h
  end

  def partition
    return __unsupported__("Enumerator: Enumerable#partition without a block") unless block_given?
    yes = []
    no = []
    each { |x|
      if yield(x)
        yes.push(x)
      else
        no.push(x)
      end
    }
    [yes, no]
  end

  def tally
    h = {}
    each { |x|
      if h.key?(x)
        h[x] = h[x] + 1
      else
        h[x] = 1
      end
    }
    h
  end

  def include?(obj)
    each { |x| return true if x == obj }
    false
  end
  alias member? include?

  def first(*a)
    if a.empty?
      each { |x| return x }
      nil
    elsif a.length == 1
      take(a[0])
    else
      __unsupported__("Enumerable#first arity")
    end
  end

  def take(n)
    r = []
    return r if n <= 0
    each { |x|
      r.push(x)
      break if r.length == n
    }
    r
  end

  def take_while
    return __unsupported__("Enumerator: Enumerable#take_while without a block") unless block_given?
    r = []
    each { |x|
      break unless yield(x)
      r.push(x)
    }
    r
  end

  def drop(n)
    r = []
    i = 0
    each { |x|
      r.push(x) if i >= n
      i = i + 1
    }
    r
  end

  def drop_while
    return __unsupported__("Enumerator: Enumerable#drop_while without a block") unless block_given?
    r = []
    dropping = true
    each { |x|
      dropping = false if dropping && !yield(x)
      r.push(x) unless dropping
    }
    r
  end

  def each_slice(n)
    return __unsupported__("Enumerator: Enumerable#each_slice without a block") unless block_given?
    return __unsupported__("Enumerable#each_slice with n <= 0 (ArgumentError)") if n <= 0
    buf = []
    each { |x|
      buf.push(x)
      if buf.length == n
        yield(buf)
        buf = []
      end
    }
    yield(buf) if buf.length > 0
    self
  end

  def each_cons(n)
    return __unsupported__("Enumerator: Enumerable#each_cons without a block") unless block_given?
    return __unsupported__("Enumerable#each_cons with n <= 0 (ArgumentError)") if n <= 0
    buf = []
    each { |x|
      buf.push(x)
      buf.shift if buf.length > n
      yield(buf.dup) if buf.length == n
    }
    self
  end

  def reverse_each
    return __unsupported__("Enumerator: Enumerable#reverse_each without a block") unless block_given?
    a = []
    each { |x| a.push(x) }
    i = a.length - 1
    while i >= 0
      yield(a[i])
      i = i - 1
    end
    self
  end

  def min_by
    return __unsupported__("Enumerator: Enumerable#min_by without a block") unless block_given?
    best = nil
    bestk = nil
    have = false
    each { |x|
      k = yield(x)
      if !have
        best = x
        bestk = k
        have = true
      else
        c = (k <=> bestk)
        return __unsupported__("Enumerable#min_by with a nil <=>") if c.nil?
        if c < 0
          best = x
          bestk = k
        end
      end
    }
    best
  end

  def max_by
    return __unsupported__("Enumerator: Enumerable#max_by without a block") unless block_given?
    best = nil
    bestk = nil
    have = false
    each { |x|
      k = yield(x)
      if !have
        best = x
        bestk = k
        have = true
      else
        c = (k <=> bestk)
        return __unsupported__("Enumerable#max_by with a nil <=>") if c.nil?
        if c > 0
          best = x
          bestk = k
        end
      end
    }
    best
  end

  def min(*a)
    return __unsupported__("Enumerable#min with an argument") unless a.empty?
    best = nil
    have = false
    each { |x|
      if !have
        best = x
        have = true
      else
        c = block_given? ? yield(x, best) : (x <=> best)
        return __unsupported__("Enumerable#min with a nil comparison") if c.nil?
        best = x if c < 0
      end
    }
    best
  end

  def max(*a)
    return __unsupported__("Enumerable#max with an argument") unless a.empty?
    best = nil
    have = false
    each { |x|
      if !have
        best = x
        have = true
      else
        c = block_given? ? yield(x, best) : (x <=> best)
        return __unsupported__("Enumerable#max with a nil comparison") if c.nil?
        best = x if c > 0
      end
    }
    best
  end

  def minmax
    [min, max]
  end

  # Insertion sort over an extracted key vector: `<=>` dispatch means user
  # classes and mixed comparables work, and it is stable (CRuby's sort is not,
  # so programs that observe tie order are outside what this models faithfully).
  def sort_by
    return __unsupported__("Enumerator: Enumerable#sort_by without a block") unless block_given?
    keys = []
    vals = []
    each { |x|
      keys.push(yield(x))
      vals.push(x)
    }
    i = 1
    while i < vals.length
      k = keys[i]
      v = vals[i]
      j = i - 1
      done = false
      while j >= 0 && !done
        c = (keys[j] <=> k)
        return __unsupported__("Enumerable#sort_by with a nil <=>") if c.nil?
        if c > 0
          keys[j + 1] = keys[j]
          vals[j + 1] = vals[j]
          j = j - 1
        else
          done = true
        end
      end
      keys[j + 1] = k
      vals[j + 1] = v
      i = i + 1
    end
    vals
  end

  def sort
    vals = []
    each { |x| vals.push(x) }
    i = 1
    while i < vals.length
      v = vals[i]
      j = i - 1
      done = false
      while j >= 0 && !done
        c = block_given? ? yield(vals[j], v) : (vals[j] <=> v)
        return __unsupported__("Enumerable#sort with a nil comparison") if c.nil?
        if c > 0
          vals[j + 1] = vals[j]
          j = j - 1
        else
          done = true
        end
      end
      vals[j + 1] = v
      i = i + 1
    end
    vals
  end

  def inject(*a)
    if block_given?
      if a.empty?
        acc = nil
        have = false
        each { |x|
          if have
            acc = yield(acc, x)
          else
            acc = x
            have = true
          end
        }
        acc
      elsif a.length == 1
        acc = a[0]
        each { |x| acc = yield(acc, x) }
        acc
      else
        __unsupported__("Enumerable#inject with a block and 2 arguments")
      end
    else
      if a.length == 1
        op = a[0]
        acc = nil
        have = false
        each { |x|
          if have
            acc = acc.send(op, x)
          else
            acc = x
            have = true
          end
        }
        acc
      elsif a.length == 2
        acc = a[0]
        op = a[1]
        each { |x| acc = acc.send(op, x) }
        acc
      else
        __unsupported__("Enumerable#inject arity")
      end
    end
  end
  alias reduce inject
end

# ─── Range ──────────────────────────────────────────────────────────────────
#
# One `each` (plus `include Enumerable`) turns Range from an opaque value into a
# collection: `map`/`to_a`/`select`/`sum`/`each_with_index`/… all follow.

class Range
  include Enumerable

  # CRuby's `range_init` **validates the endpoints**: with both ends present,
  # `lo <=> hi` must answer non-nil, or it raises `ArgumentError: bad value for
  # range` [V]. Three details, each probed rather than assumed:
  #
  #   * only *non-nil* is required. An endpoint whose `<=>` answers `"junk"`
  #     builds a Range quite happily — the check is not "is this an Integer";
  #   * a **beginless or endless** range skips the check entirely, so `(nil..nil)`,
  #     `(nil.."a")` and `("a"..nil)` are all legal;
  #   * `<=>` is dispatched on the **left** endpoint, so `Range.new(D.new, 1)`
  #     succeeds where `Range.new(1, D.new)` raises, for a `D` whose `<=>`
  #     answers 0. A `<=>` that raises propagates.
  #
  # It is prelude Ruby because it *dispatches*; the arity error
  # comes out of this signature for free (`given 1, expected 2..3` [V]). Range
  # literals `a..b`/`a...b` desugar to this send, so they are checked too.
  def self.new(lo, hi, excl = false)
    raise ArgumentError, "bad value for range" if !lo.nil? && !hi.nil? && (lo <=> hi).nil?

    __range_new_unchecked(lo, hi, excl)
  end

  def each
    return __unsupported__("Enumerator: Range#each without a block") unless block_given?
    i = self.begin
    fin = self.end
    return __unsupported__("Range#each over a beginless/endless range") if i.nil? || fin.nil?
    if exclude_end?
      while i < fin
        yield(i)
        i = i.succ
      end
    else
      while i <= fin
        yield(i)
        i = i.succ
      end
    end
    self
  end

  def cover?(x)
    lo = self.begin
    hi = self.end
    return __unsupported__("Range#cover? over a beginless/endless range") if lo.nil? || hi.nil?
    return false if x < lo
    if exclude_end?
      x < hi
    else
      x <= hi
    end
  end

  def ===(x)
    cover?(x)
  end

  # `include?`/`member?` are `cover?` for numeric ranges but *iterate* for
  # non-numeric ones (`('a'..'z').include?('cc')` is false while `cover?` is
  # true), so restrict to the numeric case rather than guess.
  def include?(x)
    lo = self.begin
    unless lo.is_a?(Integer) || lo.is_a?(Float)
      return __unsupported__("Range#include? over a non-numeric range")
    end
    cover?(x)
  end
  alias member? include?

  def size
    lo = self.begin
    hi = self.end
    unless lo.is_a?(Integer) && hi.is_a?(Integer)
      return __unsupported__("Range#size over a non-Integer range")
    end
    n = exclude_end? ? hi - lo : hi - lo + 1
    n < 0 ? 0 : n
  end
  alias count size
end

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

  def step(limit, by)
    return __unsupported__("Enumerator: Integer#step without a block") unless block_given?
    return __unsupported__("Integer#step with a zero step (ArgumentError)") if by == 0
    i = self
    if by > 0
      while i <= limit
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

# ─── Hash ───────────────────────────────────────────────────────────────────
#
# Enumerable applies to Hash (its `each` yields `[k, v]` pairs), but the methods
# below differ from the generic ones: they return a **Hash** and yield the key
# and value as *two* arguments [V].

class Hash
  include Enumerable

  def select
    return __unsupported__("Enumerator: Hash#select without a block") unless block_given?
    r = {}
    each { |k, v| r[k] = v if yield(k, v) }
    r
  end
  alias filter select

  def reject
    return __unsupported__("Enumerator: Hash#reject without a block") unless block_given?
    r = {}
    each { |k, v| r[k] = v unless yield(k, v) }
    r
  end

  def transform_values
    return __unsupported__("Enumerator: Hash#transform_values without a block") unless block_given?
    r = {}
    each { |k, v| r[k] = yield(v) }
    r
  end

  def transform_keys
    return __unsupported__("Enumerator: Hash#transform_keys without a block") unless block_given?
    r = {}
    each { |k, v| r[yield(k)] = v }
    r
  end

  def any?(*pat)
    return __unsupported__("Hash#any? with a pattern argument") unless pat.empty?
    return __unsupported__("Hash#any? without a block") unless block_given?
    each { |k, v| return true if yield(k, v) }
    false
  end

  def all?(*pat)
    return __unsupported__("Hash#all? with a pattern argument") unless pat.empty?
    return __unsupported__("Hash#all? without a block") unless block_given?
    each { |k, v| return false unless yield(k, v) }
    true
  end

  def none?(*pat)
    return __unsupported__("Hash#none? with a pattern argument") unless pat.empty?
    return __unsupported__("Hash#none? without a block") unless block_given?
    each { |k, v| return false if yield(k, v) }
    true
  end

  def count(*a)
    return __unsupported__("Hash#count with an argument") unless a.empty?
    return length unless block_given?
    n = 0
    each { |k, v| n = n + 1 if yield(k, v) }
    n
  end

  def sum(*a)
    return __unsupported__("Hash#sum arity") if a.length > 1
    return __unsupported__("Hash#sum without a block") unless block_given?
    acc = 0
    acc = a[0] if a.length == 1
    each { |k, v| acc = acc + yield(k, v) }
    acc
  end
end

class Array
  include Enumerable
end

class String
  # `delete_prefix`/`delete_suffix`/`start_with?`-adjacent trimming, in RubyCore
  # rather than as Lean rules (L62: a missing builtin should cost a few lines of
  # Ruby). `version.rb` and `vulns/purl.rb` use `delete_prefix` on URL scheme and
  # `v`-prefix handling.
  def delete_prefix(pre)
    start_with?(pre) ? self[pre.length, length - pre.length] : self
  end

  def delete_suffix(suf)
    end_with?(suf) ? self[0, length - suf.length] : self
  end
end

class Array
  # `zip` over one or more other arrays; a short partner pads with nil [V]. The
  # block form yields each tuple and returns nil.
  def zip(*others)
    out = []
    i = 0
    while i < length
      row = [self[i]]
      others.each { |o| row.push(o[i]) }
      out.push(row)
      i += 1
    end
    return out unless block_given?
    out.each { |row| yield(row) }
    nil
  end

  def dig(i, *rest)
    v = self[i]
    return v if rest.empty? || v.nil?
    v.dig(*rest)
  end

  # `[[k, v], …].to_h`, or `to_h { |e| [k, v] }` [V]. A non-pair element is a
  # TypeError naming the element's class **and its index** — `rb_ary_to_h` has the
  # index and says so, where `Enumerable#to_h`'s otherwise-identical message does
  # not [V] (L124; found writing the guard for the class-naming rule below).
  def to_h
    h = {}
    i = 0
    each do |e|
      pair = block_given? ? yield(e) : e
      unless pair.is_a?(Array) && pair.length == 2
        # `.class.to_s`, not `.class.name`: CRuby names the class through
        # `rb_class_name`, which renders an *anonymous* class by address, where
        # `Module#name` answers nil and `+` would raise. Every message in
        # this file that names a class follows that rule.
        unless pair.is_a?(Array)
          raise TypeError, "wrong element type " + pair.class.to_s + " at " + i.to_s +
                           " (expected array)"
        end
        raise ArgumentError, "wrong array length at " + i.to_s +
                             " (expected 2, was " + pair.length.to_s + ")"
      end
      h[pair[0]] = pair[1]
      i += 1
    end
    h
  end

  # Element-wise `<=>`: the first non-zero comparison wins, else length decides;
  # nil if any element pair is incomparable [V].
  def <=>(other)
    return nil unless other.is_a?(Array)
    n = length < other.length ? length : other.length
    i = 0
    while i < n
      c = self[i] <=> other[i]
      return nil if c.nil?
      return c unless c.zero?
      i += 1
    end
    length <=> other.length
  end

  # `fetch(i)` raises where `[]` returns nil, and `fetch(i, default)` /
  # `fetch(i) { … }` supply one instead.
  def fetch(i, *default)
    n = length
    j = i < 0 ? n + i : i
    if j >= 0 && j < n
      self[j]
    elsif block_given?
      yield(i)
    elsif default.length == 1
      default[0]
    else
      raise IndexError, "index " + i.to_s + " outside of array bounds: " +
                        (n.zero? ? "0...0" : (-n).to_s + "..." + n.to_s)
    end
  end
end



# ─── Kernel conversions ─────────────────────────────────────────────────────

module Kernel
  # `Integer(x, base)` is `rb_convert_to_integer`, and it is **two rules wearing
  # one name**. The version here used to be only the second half's
  # happy path — `arg.to_s.strip`, then digits — which was wrong twice over:
  #
  #   * a non-String argument is not stringified at all. It is **converted**:
  #     `to_str` (so a String-like is parsed), then `to_int`, then `to_i`, and
  #     only if none of those answers an Integer does it raise
  #     `TypeError: can't convert X into Integer`. So `Integer(obj)` for an object
  #     with a `to_i` **answers a number** where this raised, and the error class
  #     was wrong for everything else (`ArgumentError` is what an unparseable
  #     *String* gets);
  #   * the default base is **0**, not 10 — which means "look at the prefix", so
  #     `Integer("0xff")` is 255, `Integer("010")` is **8**, and `Integer("1_000")`
  #     is 1000 [V]. All three raised.
  #
  # `vulns/identify.rb` uses the base-16 form to decode a percent-escape.
  #
  # `exception: false` answers **nil** instead of raising, for both failure classes
  # [V]. It is a real keyword parameter rather than a gate because without one the
  # keyword arrives as a positional Hash (Ruby 3's rule for a method that declares
  # no keywords) and is read as the *base*.
  def Integer(arg, base = nil, exception: true)
    return __integer(arg, base) if exception

    begin
      __integer(arg, base)
    rescue ArgumentError, TypeError
      nil
    end
  end

  def __integer(arg, base)
    # `rb_check_string_type` first: a String (or a `to_str`) is *parsed*, and it is
    # the only argument a base may accompany [V].
    str = String === arg ? arg : __check_convert(arg, :to_str)
    return __parse_int(str, base.nil? ? 0 : base, arg) if String === str

    raise ArgumentError, "base specified for non string value" unless base.nil?
    return arg if Integer === arg

    if Float === arg
      # `Integer(2.9)` is 2 and `Integer(-2.9)` is -2 — truncation toward zero,
      # which is `Float#to_i`. NaN/Infinity raise `FloatDomainError`, a class this
      # model does not have, so they refuse rather than answer something else.
      return __unsupported__("Integer() of a NaN or Infinity (FloatDomainError is not modeled)") \
        if arg.nan? || arg == Float::INFINITY || arg == -Float::INFINITY

      return arg.to_i
    end

    __to_integer(arg)
  end

  # The `to_int`-then-`to_i` half, with CRuby's two different failure messages.
  # `to_int` goes through `rb_check_funcall` (so a custom `respond_to?` can refuse
  # it, and a `method_missing` can serve it) and a non-Integer answer is simply
  # **ignored**; `to_i` then decides, and *its* non-Integer answer is named in the
  # message — "can't convert X to Integer (X#to_i gives Y)", with `to`, against the
  # `into` of the no-method case [V].
  def __to_integer(arg)
    t = __check_convert(arg, :to_int)
    return t if Integer === t

    # nil/true/false have no `to_i` (nil's is a builtin CRuby does not consult
    # here), and are named literally rather than by class [V].
    unless arg.nil? || arg.equal?(true) || arg.equal?(false)
      if arg.__user_defines?(:to_i) || arg.__user_defines?(:method_missing)
        u = arg.to_i
        return u if Integer === u

        raise TypeError, "can't convert " + arg.class.to_s + " to Integer (" +
                         arg.class.to_s + "#to_i gives " + u.class.to_s + ")"
      end
    end
    raise TypeError, "can't convert " + __conv_desc(arg) + " into Integer"
  end

  # How `can't convert X into Integer` names its argument: nil/true/false
  # literally, everything else by class [V] — `Integer(:sym)` says "Symbol", not
  # ":sym". (The same rule as Lean's `coerceName`, one file over.)
  def __conv_desc(arg)
    return "nil" if arg.nil?
    return "true" if arg.equal?(true)
    return "false" if arg.equal?(false)

    arg.class.to_s
  end

  # `rb_int_parse_cstr`: strip, sign, prefix, then digits with single `_`
  # separators. `orig` is the argument the error message shows.
  def __parse_int(s, base, orig)
    return __unsupported__("Integer() with a negative base") if base < 0
    raise ArgumentError, "invalid radix " + base.to_s if base == 1 || base > 36

    t = s.strip
    neg = t.start_with?("-")
    t = t[1, t.length - 1] if neg || t.start_with?("+")
    pfx = t[0, 2].downcase
    # base 0 means "read the prefix"; an explicit base accepts only *its own*
    # prefix, so `Integer("0xff", 10)` is an error [V].
    if base.zero?
      if pfx == "0x" then base = 16; t = t[2, t.length - 2]
      elsif pfx == "0b" then base = 2; t = t[2, t.length - 2]
      elsif pfx == "0o" then base = 8; t = t[2, t.length - 2]
      elsif pfx == "0d" then base = 10; t = t[2, t.length - 2]
      elsif t.length > 1 && t.start_with?("0") then base = 8; t = t[1, t.length - 1]
      else base = 10
      end
    elsif (base == 16 && pfx == "0x") || (base == 2 && pfx == "0b") ||
          (base == 8 && pfx == "0o") || (base == 10 && pfx == "0d")
      t = t[2, t.length - 2]
    elsif base == 8 && t.length > 1 && t.start_with?("0")
      t = t[1, t.length - 1]
    end

    digits = "0123456789abcdefghijklmnopqrstuvwxyz"[0, base]
    bad = ArgumentError.new("invalid value for Integer(): " + orig.inspect)
    raise bad if t.empty? || t.start_with?("_") || t.end_with?("_")

    n = 0
    prev_us = false
    t.each_char do |c|
      if c == "_"
        raise bad if prev_us

        prev_us = true
        next
      end
      prev_us = false
      d = digits.index(c.downcase)
      raise bad if d.nil?

      n = n * base + d
    end
    neg ? -n : n
  end

  # `Kernel#Float` is the same two-rule shape, with three differences worth
  # spelling out because they are easy to assume away [V]: it does **not** consult
  # `to_str` (an object with only a `to_str` raises `TypeError`), it takes no base,
  # and its String grammar is *looser* than a Ruby float literal — `".5"` is 0.5
  # and `"5."` is 5.0, both of which are syntax errors as literals.
  def Float(arg, exception: true)
    return __float(arg) if exception

    begin
      __float(arg)
    rescue ArgumentError, TypeError
      nil
    end
  end

  def __float(arg)
    return arg if Float === arg
    return arg.to_f if Integer === arg
    # nil/true/false are refused **before** the `to_f` probe, as CRuby's `NIL_P`
    # test is: the prelude defines `NilClass#to_f`, so without this `Float(nil)`
    # answered 0.0 where CRuby raises [V].
    raise TypeError, "can't convert " + __conv_desc(arg) + " into Float" \
      if arg.nil? || arg.equal?(true) || arg.equal?(false)

    if String === arg
      bad = ArgumentError.new("invalid value for Float(): " + arg.inspect)
      t = arg.strip
      # Hexadecimal floats (`"0x1p3"` is 8.0) are a second grammar with its own
      # rounding, and refusing is better than a wrong number.
      return __unsupported__("Float() of a hexadecimal float string") \
        if t.downcase.start_with?("0x") || t.downcase.start_with?("-0x") ||
           t.downcase.start_with?("+0x")
      raise bad unless /\A[+-]?(?:[0-9][0-9_]*)?(?:\.[0-9_]*)?(?:[eE][+-]?[0-9][0-9_]*)?\z/.match?(t)
      # the grammar above still admits `""`, `"."`, `"+"` and `"1_"`-style
      # separators at an edge, so the digit-shape checks are explicit
      raise bad unless /[0-9]/.match?(t)
      raise bad if /__|_\z|\._|_\.|\A_|[eE]_|_[eE]/.match?(t)

      return t.gsub("_", "").to_f
    end

    t = __check_convert(arg, :to_f)
    return t if Float === t

    unless arg.nil? || arg.equal?(true) || arg.equal?(false)
      if arg.__user_defines?(:to_f) || arg.__user_defines?(:method_missing)
        raise TypeError, "can't convert " + arg.class.to_s + " to Float (" +
                         arg.class.to_s + "#to_f gives " + t.class.to_s + ")"
      end
    end
    raise TypeError, "can't convert " + __conv_desc(arg) + " into Float"
  end

  # `format("%%%02X", n)` and the handful of directives the slice uses.
  def format(fmt, *args)
    out = ""
    i = 0
    ai = 0
    while i < fmt.length
      c = fmt[i]
      if c != "%"
        out += c
        i += 1
        next
      end
      j = i + 1
      flags = ""
      while j < fmt.length && "0-+ #".include?(fmt[j])
        flags += fmt[j]
        j += 1
      end
      width = ""
      while j < fmt.length && "0123456789".include?(fmt[j])
        width += fmt[j]
        j += 1
      end
      return __unsupported__("format: unterminated directive") if j >= fmt.length
      conv = fmt[j]
      i = j + 1
      if conv == "%"
        out += "%"
        next
      end
      v = args[ai]
      ai += 1
      body = case conv
             when "d", "i" then v.to_i.to_s
             when "s" then v.to_s
             when "X" then __to_base(v.to_i, 16).upcase
             when "x" then __to_base(v.to_i, 16)
             when "o" then __to_base(v.to_i, 8)
             when "b" then __to_base(v.to_i, 2)
             else return __unsupported__("format directive %" + conv)
             end
      w = width.empty? ? 0 : width.to_i
      pad = flags.include?("0") ? "0" : " "
      body = pad * (w - body.length) + body if body.length < w
      out += body
    end
    out
  end

  def __to_base(n, base)
    return "0" if n.zero?
    neg = n.negative?
    n = -n if neg
    digits = "0123456789abcdefghijklmnopqrstuvwxyz"
    s = ""
    while n.positive?
      s = digits[n % base] + s
      n /= base
    end
    neg ? "-" + s : s
  end

  # `rb_Array`: nil → [], then `to_ary`, then `to_a`, else a one-element array
  # [V]. `vulns/vulnerability.rb` uses it three times to normalize optional OSV
  # list fields.
  #
  # Both conversions are `rb_check_funcall`, not `respond_to?`: the older
  # spelling missed a `method_missing`-supplied `to_ary` entirely and, worse,
  # *used* a non-Array answer — `Array(o)` for a `to_ary` returning `"nope"`
  # answered `"nope"` where CRuby raises. The `respond_to?` arm survives for the
  # **core** `to_a`s (Hash, Range, Struct, MatchData), which `__check_convert`
  # cannot see: it is `rb_check_funcall` over `__user_defines?`, and a builtin
  # definition is not a user one.
  def Array(arg)
    return [] if arg.nil?

    r = __check_array_type(arg)
    return r unless r.nil?

    if arg.__user_defines?(:to_a) || arg.__user_defines?(:method_missing)
      u = __check_convert(arg, :to_a)
      return u if u.is_a?(Array)

      unless u.nil?
        raise TypeError, "can't convert " + arg.class.to_s + " to Array (" +
                         arg.class.to_s + "#to_a gives " + u.class.to_s + ")"
      end
    elsif arg.respond_to?(:to_a)
      return arg.to_a
    end

    [arg]
  end
end

class NilClass
  def to_i = 0

  def to_f = 0.0

  def to_h = {}
end

class Hash
  # `dig(a, b, …)`: follow the chain, stopping at the first nil [V]. A non-nil
  # intermediate that cannot be dug raises TypeError, which falls out of the
  # `dig` send below.
  def dig(key, *rest)
    v = self[key]
    return v if rest.empty? || v.nil?
    v.dig(*rest)
  end

  # `compact` drops nil *values*; `compact!` is deliberately absent until asked
  # for (it returns nil when nothing changed, which is easy to get wrong).
  def compact
    h = {}
    each { |k, v| h[k] = v unless v.nil? }
    h
  end
end

# ─── Dispatching repr: the prelude twins ────────────────────────────────────
#
# Pure repr (`Repr.lean`) renders a value without running any Ruby, which is fast
# and is what almost every program needs. It cannot speak for a value whose class
# — or whose *contents* — override `inspect`/`to_s`, because honouring that means
# **dispatching**, and a builtin cannot push a frame.
#
# So each such builtin defers to a twin here under a different name. The
# different name is what makes this cheap: it shadows nothing, so no purity answer
# changes, and `Repr` stays the fast path for everything it can still handle. The
# twins then recurse through *ordinary dispatch*, which is exactly the behaviour
# that was missing — `[custom].inspect` renders each element with its own
# `inspect`, and a plain object renders each ivar with its own.
#
# `__write` and `__addr_str` are the two primitives they need: append a String to
# stdout with no rendering, and the `0x…` a default `inspect` carries.
class Object
  # `rb_obj_as_string`: **the** way a C-level renderer turns a value into a
  # String. It calls `to_s`, and if that answers something that is not a String it
  # falls back to the default `#<C:0x…>` form — CRuby never lets a non-String out.
  # A value that already *is* a String is used verbatim, so a redefined
  # `String#to_s` is not called [V].
  #
  # Every twin below renders through this and `__as_inspect` rather than through a
  # bare `to_s`/`inspect`, because a bare one is exactly the bug: `[BadToS.new].join`
  # raised `TypeError: no implicit conversion of Integer into String` where CRuby
  # answers `#<BadToS:0x…>`. The desugaring of string interpolation calls this too
  # (desugar C38), which is why the desugar harness's wrapper defines a twin of it
  # in plain Ruby — the same rule has to hold on both sides of the round-trip.
  def __as_string
    return self if String === self

    s = self.to_s
    String === s ? s : __any_to_s
  end

  # `rb_inspect`: `inspect`, and then **`rb_obj_as_string` of the result** — which
  # is why `p Bar.new` prints `1` for a `Bar#inspect` that answers `1`, rather than
  # raising [V]. Note it is the *result* that is coerced here, not the receiver.
  def __as_inspect
    v = self.inspect
    String === v ? v : v.__as_string
  end

  # Native Object#inspect uses the checked hook and continuation in L289.
  def __to_s_slow = __any_to_s

  # `p` returns its argument (or the array of them, or nil for none) [V].
  def __p_slow(*args)
    args.each { |a| __write(a.__as_inspect + "\n") }
    return nil if args.empty?
    return args[0] if args.length == 1

    args
  end

  def __print_slow(*args)
    args.each { |a| __write(a.__as_string) }
    nil
  end

  # `puts` flattens arrays, prints a blank line for nil, skips empty arrays, and
  # does not double a newline the value already ends with [V].
  def __puts_slow(*args)
    return __write("\n") if args.empty?

    args.each { |a| __puts_one(a) }
    nil
  end

  # `rb_io_puts` asks each argument for `to_ary` before rendering it, so an
  # object that answers one is *flattened* and one that answers the wrong type
  # raises — neither of which a payload test can see. Since L133 `toAryDefer?`
  # routes such an argument here instead of gating `puts`.
  def __puts_one(a)
    return __write("\n") if a.nil?

    unless String === a
      arr = __check_array_type(a)
      unless arr.nil?
        return nil if arr.empty?

        arr.each { |e| __puts_one(e) }
        return nil
      end
    end

    str = a.__as_string
    __write(str)
    __write("\n") unless str.end_with?("\n")
    nil
  end
end

class Array
  def __inspect_slow = "[" + map { |e| e.__as_inspect }.join(", ") + "]"

  def __to_s_slow = __inspect_slow

  # `join` renders each element with `to_s`, flattens nested arrays, and renders
  # nil as the empty string [V].
  def __join_slow(sep = nil)
    # The separator goes through `StringValue` (`to_str`), **not** `to_s`: a String
    # is used verbatim, so `["a"].join("-")` is unaffected by a redefined
    # `String#to_s` [V]. Calling `to_s` here made that program raise `TypeError:
    # no implicit conversion of Integer into String`. A non-String
    # separator gates, exactly as the pure `joinImpl` does.
    s = if sep.nil?
          ""
        elsif String === sep
          sep
        else
          return __unsupported__("Array#join with a non-String separator")
        end
    parts = []
    __join_collect(parts)
    out = ""
    i = 0
    while i < parts.length
      out += s unless i.zero?
      out += parts[i]
      i += 1
    end
    out
  end

  # `ary_join_one`: a nested Array is joined recursively — and "nested" is
  # `rb_check_array_type`, not `is_a?(Array)`, so an element answering `to_ary`
  # is joined too (`[Pair.new].join(",")` is `"7,8"`, not `"#<Pair:0x…>"`). Found
  # by probing L133's other sites; `to_ary` is tried **before** `to_s`, which is
  # why it cannot be left to `__as_string`.
  def __join_collect(parts)
    each do |e|
      if e.nil?
        parts.push("")
      else
        sub = String === e ? nil : __check_array_type(e)
        if sub.nil?
          parts.push(e.__as_string)
        else
          sub.__join_collect(parts)
        end
      end
    end
    nil
  end
end

class Range
  # A **nil endpoint prints as nothing** — `(1..nil).inspect` is `"1.."` — except
  # when both are nil, which prints `"nil..nil"` [V]. `to_s` needs no such case:
  # `nil.to_s` is `""` already, so `(nil..nil).to_s` really is `".."`. The Lean
  # twin in `Repr.lean` carries the same rule.
  def __inspect_slow
    dots = exclude_end? ? "..." : ".."
    lo = self.begin
    hi = self.end
    return "nil" + dots + "nil" if lo.nil? && hi.nil?

    (lo.nil? ? "" : lo.__as_inspect) + dots + (hi.nil? ? "" : hi.__as_inspect)
  end

  def __to_s_slow
    self.begin.__as_string + (exclude_end? ? "..." : "..") + self.end.__as_string
  end
end

class Exception
  # `Exception#message` **is** `to_s` (`exc_message` is one `rb_funcall`), so a
  # user `to_s` shows through it and a user `message` changes nothing about
  # `to_s`/`inspect` [V]. As a Lean builtin sharing `to_s`'s arm it read the
  # payload directly, and `E.new("boom").message` answered "boom" for a class whose
  # `to_s` says otherwise. Prelude Ruby is the only spelling that dispatches
  #. Note it does not coerce: a `to_s` answering `1` makes `message`
  # answer **1** [V].
  def message = to_s

  # `rb_exc_inspect`: `rb_obj_as_string(exc)` — so the *dispatched* `to_s`, coerced
  # — and the bare class name when that is empty [V].
  def __inspect_slow
    s = __as_string
    return self.class.to_s if s.empty?

    "#<" + self.class.to_s + ": " + s + ">"
  end
end

# The native throw constructor passes tag, value, then the raw format String.
class UncaughtThrowError
  def initialize(*args)
    if args.length < 2
      raise ArgumentError, "wrong number of arguments (given #{args.length}, expected 2+)"
    end
    tag = args.shift
    value = args.shift
    super(*args)
    __throw_metadata(tag, value)
    self
  end
end

# Native specialized exception initializers delegate their message to super.
# Metadata arguments/keywords await their own payload model.
class NameError
  def initialize(*args, **kw)
    if args.length > 1 || !kw.empty?
      __unsupported__("NameError initializer metadata")
    end
    super(*args)
    self
  end
end

class NoMethodError
  def initialize(*args, **kw)
    if args.length > 1 || !kw.empty?
      __unsupported__("NoMethodError initializer metadata")
    end
    super(*args)
    self
  end
end

class KeyError
  def initialize(*args, **kw)
    if args.length > 1 || !kw.empty?
      __unsupported__("KeyError initializer metadata")
    end
    super(*args)
    self
  end
end

class FrozenError
  def initialize(*args, **kw)
    if args.length > 1 || !kw.empty?
      __unsupported__("FrozenError initializer metadata")
    end
    super(*args)
    self
  end
end

class Hash
  def __inspect_slow
    return "{}" if empty?

    "{" + map { |k, v| __hash_key_repr(k) + " " + v.__as_inspect }.join(", ") + "}"
  end

  def __to_s_slow = __inspect_slow

  # A Symbol key with an identifier-like name renders `k: v`; everything else
  # renders `k => v` [V].
  def __hash_key_repr(k)
    return k.__as_inspect + " =>" unless k.is_a?(Symbol)

    str = k.to_s
    ident = !str.empty? && !"0123456789".include?(str[0]) &&
            str.each_char.all? { |c| c == "_" || c == "?" || c == "!" || c == "=" ||
                                     "abcdefghijklmnopqrstuvwxyz".include?(c.downcase) ||
                                     "0123456789".include?(c) }
    ident ? str + ":" : str.inspect + ":"
  end
end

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

# ─── Pathname — the pure path half ─────────────────────────────────────────
#
# `Version.detect` wraps its argument in `Pathname(spec)` and then asks it for
# `to_s`, `basename`, `dirname` and Homebrew's own `stem` — all pure string
# operations on the path, with no filesystem access anywhere in the slice. So
# `Pathname` is a wrapper over a String with exactly those, plus the
# `extname`/`sub`/`==`/`inspect` that fall out; anything else on an *instance*
# routes to `method_missing` and gates by name, the same guard `URI` uses, so
# `Pathname#exist?` refuses rather than answering. The class-side surface needs
# no guard: `Pathname.glob` and its siblings are a lookup miss that dispatch
# resolves against the generated CRuby name tables, so a real one gates by name
# and a name no Ruby defines raises the ordinary `NoMethodError`.
#
# `Pathname#stem`, which `Version.detect` also calls, is deliberately **not**
# here: it is Homebrew's own extension (`extend/pathname.rb:187`), not Ruby's, so
# putting it in the prelude would make the model answer something the control —
# running the same program without Homebrew's boot path — cannot. It belongs in
# the difftest harness's stub set, alongside `blank?`.
class Pathname
  include Comparable

  def initialize(path)
    @path = path.to_s
  end

  def to_s = @path

  def to_path = @path

  def inspect = "#<Pathname:" + @path + ">"

  def <=>(other) = other.is_a?(Pathname) ? (@path <=> other.to_s) : nil

  def ==(other) = other.is_a?(Pathname) && @path == other.to_s

  def eql?(other) = self == other

  def basename(suffix = nil)
    Pathname.new(suffix.nil? ? File.basename(@path) : File.basename(@path, suffix))
  end

  def dirname = Pathname.new(File.dirname(@path))

  def extname = File.extname(@path)

  def sub(*args, &blk) = Pathname.new(@path.sub(*args, &blk))

  def empty? = @path.empty?

  def method_missing(name, *args, **kw, &blk)
    __unsupported__("Pathname#" + name.to_s + " (only the pure path operations are modeled)")
  end

  def respond_to_missing?(name, include_private = false)
    true
  end
end

module Kernel
  def Pathname(arg)
    arg.is_a?(Pathname) ? arg : Pathname.new(arg)
  end
end

# ─── File — the pure path operations only ───────────────────────────────────
#
# `File` is a filesystem class, and the slice reaches exactly one of its
# methods: `File.basename(url)` in `vulns/identify.rb`, used to chop the last
# component off a *URL*. That operation is pure string manipulation with no
# effect at all, so it is modeled. Every other class method of CRuby's `File` is
# a lookup miss that dispatch resolves against the generated CRuby name tables:
# a real one (`File.mtime`) declines with a named reason, and a name that is not
# Ruby's (`File.zzz`) raises the ordinary `NoMethodError`, as CRuby does. There
# is no blanket `method_missing` here: it would answer a gate for a name no
# Ruby defines, and hide the real method set.
class File
  SEPARATOR = "/"

  def self.basename(path, suffix = nil)
    s = path.to_s
    parts = s.split("/")
    base = parts.empty? ? (s.empty? ? "" : "/") : parts[parts.length - 1]
    return base if suffix.nil?
    return base if suffix == base
    if suffix == ".*"
      i = base.length - 1
      while i > 0
        return base[0, i] if base[i] == "."
        i -= 1
      end
      base
    else
      base.end_with?(suffix) ? base[0, base.length - suffix.length] : base
    end
  end

  def self.extname(path)
    b = basename(path)
    i = b.length - 1
    while i > 0
      return b[i, b.length - i] if b[i] == "."
      i -= 1
    end
    ""
  end

  def self.dirname(path)
    s = path.to_s
    i = s.length - 1
    while i >= 0
      if s[i] == "/"
        return "/" if i.zero?
        return s[0, i]
      end
      i -= 1
    end
    "."
  end

  def self.join(*parts)
    parts.map { |x| x.to_s }.join("/")
  end
end

class String
  # `sub`/`gsub` live here because of the **block form**, which a builtin cannot
  # serve: it has to call back into the interpreter once per match. The
  # two-argument replacement form stays a primitive (`__sub_rep`/`__gsub_rep`)
  # and this only dispatches to it, so the common path costs one extra send.
  #
  # The loop walks **absolute offsets into `self`** via `__search_at`, and that is
  # not a style choice. The earlier version matched against a progressively
  # shortened `rest`, which re-anchored the pattern at every step: `\A` and `^`
  # matched at each remainder's start, so `"12".gsub(/\A\d/) { "X" }` answered
  # `"XX"` where CRuby answers `"X2"` — a **wrong answer** that no corpus reached
  # until the W4b heads generated anchored patterns. Offsets also make `$~`
  # come out right: `__search_at` sets it per iteration, so a block can read `$1`,
  # and the spans are relative to the whole string rather than to a remainder.
  #
  # A **zero-width** match advances one character, without which
  # `"aaa".gsub(/a*/) { "X" }` would not terminate.
  def sub(pat, rep = nil, &blk)
    __match_to_caller
    return __sub_rep(pat, rep) unless rep.nil?
    return __unsupported__("String#sub with neither a replacement nor a block") if blk.nil?
    re = pat.is_a?(Regexp) ? pat : Regexp.new(Regexp.escape(pat))
    m = __search_at(re, 0)
    return self if m.nil?
    b = m.begin(0)
    e = m.end(0)
    self[0, b].to_s + blk.call(m[0]).to_s + self[e, length - e].to_s
  end

  def gsub(pat, rep = nil, &blk)
    __match_to_caller
    return __gsub_rep(pat, rep) unless rep.nil?
    return __unsupported__("String#gsub with neither a replacement nor a block") if blk.nil?
    re = pat.is_a?(Regexp) ? pat : Regexp.new(Regexp.escape(pat))
    out = ""
    cur = 0        # absolute offset of the first character not yet copied out
    last = nil     # begin offset of the last successful match, for `$~`
    guard = 0
    while guard <= length + 1
      guard += 1
      m = __search_at(re, cur)
      break if m.nil?
      b = m.begin(0)
      e = m.end(0)
      last = b
      out += self[cur, b - cur].to_s + blk.call(m[0]).to_s
      if e == b
        out += self[e, 1].to_s
        cur = e + 1
      else
        cur = e
      end
      break if cur > length
    end
    out += self[cur, length - cur].to_s if cur <= length
    # CRuby leaves `$~` at the **last successful** match, not at the failed search
    # that ended the loop [V]. Re-searching from that match's own start finds it
    # again (leftmost-first), which is cheaper than carrying the MatchData.
    __search_at(re, last) unless last.nil?
    out
  end

  # `partition`/`rpartition` split around the first / last occurrence of a
  # String separator and always return three parts [V]; a miss puts the whole
  # string in the *head* for `partition` and in the *tail* for `rpartition`.
  # `index`/`rindex` for a String needle (a Regexp needle would go through the
  # matcher and is not needed here).
  def index(needle, start = 0)
    __match_to_caller
    i = start < 0 ? length + start : start
    i = 0 if i < 0
    # A **Regexp** needle searches with the engine and sets `$~`, exactly as
    # `match` does [V]. Without this branch `needle.length` raised NoMethodError
    # where CRuby answers an offset — a wrong answer, not a gate.
    if needle.is_a?(Regexp)
      m = __search_at(needle, i)
      return m.nil? ? nil : m.begin(0)
    end
    n = needle.length
    while i + n <= length
      return i if self[i, n] == needle
      i += 1
    end
    nil
  end

  def rindex(needle, start = nil)
    # Backward search with a pattern is its own algorithm (CRuby scans right to
    # left for the *last* match); not modeled rather than approximated.
    return __unsupported__("String#rindex with a Regexp needle") if needle.is_a?(Regexp)
    n = needle.length
    i = (start.nil? ? length - n : (start < 0 ? length + start : start))
    i = length - n if i > length - n
    while i >= 0
      return i if self[i, n] == needle
      i -= 1
    end
    nil
  end

  def each_char
    return to_enum_chars unless block_given?
    __each_char_blk { |c| yield(c) }
  end

  # `each_char` without a block would need an Enumerator; the two prelude uses
  # (`all?`, `format`'s digit scan) always pass one, and `chars` covers the rest.
  def to_enum_chars
    chars
  end

  def __each_char_blk
    return __unsupported__("Enumerator: String#each_char without a block") unless block_given?
    i = 0
    while i < length
      yield(self[i, 1])
      i += 1
    end
    self
  end

  def partition(sep)
    i = index(sep)
    return [self, "", ""] if i.nil?
    [self[0, i], sep, self[i + sep.length, length - i - sep.length]]
  end

  def rpartition(sep)
    i = rindex(sep)
    return ["", "", self] if i.nil?
    [self[0, i], sep, self[i + sep.length, length - i - sep.length]]
  end

  # `tr` over explicit character lists and `a-z` ranges, with `^` negation. The
  # `to`-list is padded with its last character, and an empty `to` deletes [V].
  def tr(from, to)
    neg = from.start_with?("^") && from.length > 1
    src = __tr_expand(neg ? from[1, from.length - 1] : from)
    dst = __tr_expand(to)
    out = ""
    each_char do |c|
      hit = src.include?(c)
      hit = !hit if neg
      if !hit
        out += c
      elsif dst.empty?
        # delete
      elsif neg
        out += dst[dst.length - 1]
      else
        i = src.index(c)
        out += (i < dst.length ? dst[i] : dst[dst.length - 1])
      end
    end
    out
  end

  def __tr_expand(spec)
    out = []
    i = 0
    while i < spec.length
      if i + 2 < spec.length && spec[i + 1] == "-"
        a = spec[i].ord
        b = spec[i + 2].ord
        while a <= b
          out.push(a.chr)
          a += 1
        end
        i += 3
      else
        out.push(spec[i])
        i += 1
      end
    end
    out
  end

  # ── Encodings ──
  #
  # The model has exactly two: UTF-8 and ASCII-8BIT. A binary String's payload
  # holds one *character per byte*, which is what makes `Purl.encode` —
  # `component.b.gsub(…) { |c| "%%%02X" % c.ord }` — answer `caf%C3%A9` for
  # `"café"` rather than the character-wise `caf%E9` (L110 gated on this).
  #
  # These are one line each over a Lean primitive, and they are here rather than
  # in Lean for L115's reason: the *interesting* part of `force_encoding` is
  # dispatching `Encoding#name` on its argument, which a builtin cannot do.
  #
  # There is a **third** CRuby encoding this model does not track: `US-ASCII`,
  # which CRuby gives to every String it *synthesizes* rather than reads from
  # source — `65.chr`, `1.to_s`, `:a.to_s`, `nil.to_s`, `[1,2].join`,
  # `/a/.source`, `1.inspect` are all US-ASCII while a literal is UTF-8 [V].
  # Tracking it needs a third tag threaded through ~40 String-producing rules;
  # `slice-gates.md` carries it as a known gap.
  #
  # So `encoding` answers only what the tag actually determines: BINARY, or
  # UTF-8 for a String holding a non-ASCII byte (which no US-ASCII String can).
  # For an ASCII-only String it hands back `Encoding.__undetermined`, whose
  # *observations* gate — it is still the right thing to pass to
  # `force_encoding`, which is the only use the slice makes of it
  # (`Identify.decode` ends `.force_encoding(component.encoding)`).
  def encoding
    return Encoding::BINARY if __binary?
    return Encoding::UTF_8 unless __bytes.all? { |x| x < 128 }
    Encoding.__undetermined
  end

  # `force_encoding` **mutates and returns self**, which is why it goes through
  # `__force_*` rather than the copying `__as_*` that `b` uses.
  def force_encoding(enc)
    # `__name_raw`, not `name`: the undetermined encoding refuses to *name*
    # itself but is UTF-8-or-US-ASCII, and re-tagging as either leaves the bytes
    # alone — `__force_utf8` gates on an invalid sequence in both readings.
    n = enc.is_a?(Encoding) ? (enc.__name_raw || "UTF-8") : enc.to_s
    if n == "ASCII-8BIT" || n == "BINARY" || n == "ascii-8bit" || n == "binary"
      __force_binary
    elsif n == "UTF-8" || n == "utf-8"
      __force_utf8
    else
      __unsupported__("String#force_encoding to " + n)
    end
  end

  def bytes = __bytes

  def each_byte
    return __unsupported__("Enumerator: String#each_byte without a block") unless block_given?
    __bytes.each { |x| yield(x) }
    self
  end

  # `b` is a *copy* in ASCII-8BIT, so it is the non-mutating primitive.
  # String#b is native: it copies without dispatching Ruby conversion/copy hooks.
end

# ─── Encoding ───────────────────────────────────────────────────────────────
#
# Two real instances and one honest placeholder are the whole class: the model's
# Strings are either UTF-8 or ASCII-8BIT, and `UNDETERMINED` stands for
# "UTF-8 or US-ASCII, and this model does not track which" — see `String#encoding`
# above for why that is a refusal rather than a guess.
#
# `ASCII_8BIT` is `BINARY` *by identity*, matching CRuby, where
# `Encoding::BINARY.equal?(Encoding::ASCII_8BIT)` is true [V] — `BINARY` is the
# alias and `ASCII-8BIT` the `name`, which is why `name` and `inspect` disagree
# about which spelling to use.
#
# Anything else CRuby's Encoding can do (`list`, `default_external`,
# `compatible?`, `Encoding.find`) is absent, so it gates by the shadow rule
# rather than by a `method_missing` guard.
class Encoding
  def initialize(name)
    @name = name
  end

  # The raw tag, `nil` for the undetermined one. Not CRuby API — it exists so
  # `String#force_encoding` can act on an encoding that refuses to name itself.
  def __name_raw = @name

  def __gate = __unsupported__("Encoding of an ASCII-only String (US-ASCII vs UTF-8 is not tracked)")

  def name = @name.nil? ? __gate : @name

  def to_s = name

  def inspect
    return __gate if @name.nil?
    @name == "UTF-8" ? "#<Encoding:UTF-8>" : "#<Encoding:BINARY (ASCII-8BIT)>"
  end

  def ==(other)
    return __gate if @name.nil?
    return false unless other.is_a?(Encoding)
    return other.__gate if other.__name_raw.nil?
    other.__name_raw == @name
  end

  def eql?(other) = self == other

  UTF_8 = new("UTF-8")
  BINARY = new("ASCII-8BIT")
  ASCII_8BIT = BINARY

  # The "UTF-8 or US-ASCII, and the model does not know which" instance. One
  # object, memoized, so identity is stable across calls the way the real
  # constants' is.
  UNDETERMINED = new(nil)

  def self.__undetermined = UNDETERMINED
end

# ─── Struct ─────────────────────────────────────────────────────────────────
#
# `Struct.new(:a, :b)` returns a **class**, so the whole feature is a class
# factory: `Class.new` plus `define_method`, both of which the model already has
#. That is the thesis of this project made concrete — a "core class"
# that is really a metaprogramming pattern costs prelude Ruby, not Lean rules.
#
# It could not live here before L103: `inspect`, `to_s` and `==` are part of a
# Struct's contract, and defining any of them in the prelude used to turn off
# pure repr for the whole program.
class Struct
  # `keyword_init: nil` (the default) accepts *either* calling convention, which
  # is what CRuby does for a struct that was not created with an explicit
  # `keyword_init:` [V].
  def self.new(*names, keyword_init: nil, &body)
    return __unsupported__("Struct.new with no members") if names.empty?
    return __unsupported__("Struct.new(\"Name\") (named struct constant)") if names[0].is_a?(String)
    syms = names.map { |n| n.to_sym }
    kwi = keyword_init
    # `Class.new { … }` (block form) is not modeled; `Class.new` + `class_eval`
    # is the same thing and both halves are.
    cls = Class.new
    cls.class_eval do
      define_singleton_method(:members) { syms.dup }

      define_method(:members) { syms.dup }

      define_method(:initialize) do |*a, **kw|
        if kwi == true || (kwi.nil? && a.empty? && !kw.empty?)
          bad = kw.keys.reject { |k| syms.include?(k) }
          raise ArgumentError, "unknown keywords: " + bad.map { |k| k.inspect }.join(", ") unless bad.empty?
          syms.each { |s| instance_variable_set("@" + s.to_s, kw[s]) }
        else
          raise ArgumentError, "struct size differs" if a.length > syms.length
          i = 0
          while i < syms.length
            instance_variable_set("@" + syms[i].to_s, a[i])
            i += 1
          end
        end
        nil
      end

      syms.each do |s|
        define_method(s) { instance_variable_get("@" + s.to_s) }
        define_method(s.to_s + "=") { |v| instance_variable_set("@" + s.to_s, v) }
      end

      define_method(:to_a) { syms.map { |s| send(s) } }
      define_method(:deconstruct) { syms.map { |s| send(s) } }

      define_method(:to_h) do
        h = {}
        syms.each { |s| h[s] = send(s) }
        h
      end

      define_method(:[]) do |k|
        if k.is_a?(Integer)
          i = k < 0 ? syms.length + k : k
          raise IndexError, "offset " + k.to_s + " too large for struct(size:" + syms.length.to_s + ")" if i < 0 || i >= syms.length
          send(syms[i])
        else
          key = k.to_sym
          raise NameError, "no member '" + k.to_s + "' in struct" unless syms.include?(key)
          send(key)
        end
      end

      define_method(:==) do |other|
        other.class == self.class && syms.all? { |s| send(s) == other.send(s) }
      end

      define_method(:eql?) { |other| self == other }

      define_method(:each) do |&blk|
        return __unsupported__("Enumerator: Struct#each without a block") if blk.nil?
        syms.each { |s| blk.call(send(s)) }
        self
      end

      define_method(:size) { syms.length }
      define_method(:length) { syms.length }

      define_method(:inspect) do
        parts = syms.map { |s| s.to_s + "=" + send(s).inspect }
        nm = self.class.name
        "#<struct " + (nm.nil? ? "" : nm + " ") + parts.join(", ") + ">"
      end

      define_method(:to_s) { inspect }
    end
    cls.class_eval(&body) unless body.nil?
    cls
  end
end

# ─── Marshal ────────────────────────────────────────────────────────────────
#
# Format 4.8, for the values that carry no user code: `nil`, `true`, `false`,
# Integer, Float, Symbol, String, Array, Hash (without a default), Range, and
# plain instances of program-defined classes (class name and instance
# variables). The object table (`@` links) and the symbol table (`;` links)
# give shared and cyclic structure its identity on both sides.
#
# `dump` is a fold over the value into an ASCII-8BIT String. `load` rebuilds the
# value with ordinary sends — `Array#push`, `Hash#[]=`, `allocate`,
# `instance_variable_set` — so restoring a Hash calls `#hash` and `#eql?` on its
# keys exactly as CRuby's `rb_hash_aset` does. CRuby calls none of those
# methods by name, so a program that redefines one of them is declined rather
# than run through its own definition.
#
# Declined, by `__unsupported__`, rather than approximated:
#
# * the user hooks `marshal_dump`/`marshal_load` and `_dump`/`_load`, and the
#   records they write (`U`, `u`);
# * an ASCII-only String that is not ASCII-8BIT: CRuby writes `E` true for
#   UTF-8 and false for US-ASCII, and this model does not track which of the
#   two such a String is (see `String#encoding`);
# * a Float outside CRuby's flonum range (including `-0.0`, `NaN` and the
#   infinities) or an Integer outside the fixnum range, met twice: those are
#   heap objects in CRuby, linked by identity, which the model's values lack;
# * anything `__marshal_kind` has no answer for: a singleton class, a subclass
#   of a core class, instance variables on a String, Array, Hash or Range,
#   classes and modules, Structs, exceptions, and library-defined classes;
# * an IO argument, a depth limit, a `proc` or `freeze:` argument, and a stream
#   from an older minor version.
module Marshal
  MAJOR_VERSION = 4
  MINOR_VERSION = 8

  def self.dump(obj, *rest)
    return __unsupported__("Marshal.dump to an IO or with a depth limit") unless rest.empty?
    # The state is an Array, not a Hash: a Hash holding the value would be
    # searched by every lookup, and a cyclic value has no end.
    # [output, object table, entry count, flonum entries, heap values seen, symbols]
    st = ["".b, [], 0, {}, {}, []]
    st[0] << 4.chr
    st[0] << 8.chr
    __w_object(obj, st)
    st[0]
  end

  def self.load(source, *rest)
    return __unsupported__("Marshal.load with a proc or freeze:") unless rest.empty?
    return __unsupported__("Marshal.load from an IO") unless source.is_a?(String)
    # [bytes, position, object table, symbols]
    st = [source.bytes, 0, [], []]
    major = __r_byte(st)
    minor = __r_byte(st)
    if major != 4 || minor > 8
      raise TypeError, "incompatible marshal file format (can't be read)\n\tformat version 4.8 required; " +
                       major.to_s + "." + minor.to_s + " given"
    end
    return __unsupported__("Marshal.load of a format 4." + minor.to_s + " stream") if minor < 8
    __r_object(st)
  end

  # ── dump ──

  def self.__w_byte(b, st) = st[0] << b.chr

  # `w_long`: 0; 1..122 as n+5; -123..-1 as n-5; otherwise a byte count (negated
  # for a negative number) and that many little-endian bytes.
  def self.__w_long(n, st)
    if n == 0
      __w_byte(0, st)
    elsif n > 0 && n < 123
      __w_byte(n + 5, st)
    elsif n < 0 && n > -124
      __w_byte((n - 5) % 256, st)
    else
      bytes = []
      x = n
      loop do
        bytes.push(x % 256)
        x /= 256
        break if x == 0 || x == -1
      end
      __w_byte(n > 0 ? bytes.length : 256 - bytes.length, st)
      bytes.each { |b| __w_byte(b, st) }
    end
  end

  def self.__w_bytes(str, st)
    raw = str.b
    __w_long(raw.bytes.length, st)
    st[0] << raw
  end

  # A new entry in the object table, which `@` links count into.
  def self.__w_remember(obj, st)
    st[1].push([obj, st[2]])
    st[2] += 1
  end

  def self.__w_link?(obj, st)
    st[1].each do |pair|
      if pair[0].equal?(obj)
        __w_byte(64, st) # '@'
        __w_long(pair[1], st)
        return true
      end
    end
    false
  end

  def self.__w_symbol(sym, st)
    i = st[5].index(sym)
    unless i.nil?
      __w_byte(59, st) # ';'
      __w_long(i, st)
      return
    end
    s = sym.to_s
    ascii = s.bytes.all? { |b| b < 128 }
    return __unsupported__("Marshal.dump of a Symbol in ASCII-8BIT") if !ascii && s.__binary?
    __w_byte(73, st) unless ascii # 'I'
    __w_byte(58, st) # ':'
    __w_bytes(s, st)
    st[5].push(sym)
    return if ascii
    __w_long(1, st)
    __w_symbol(:E, st)
    __w_byte(84, st) # 'T'
  end

  # CRuby's `w_float`: the shortest round-trip digits, written plainly or with
  # an exponent by the same rule as marshal.c. The digits come from
  # `Float#to_s`, which produces the same shortest representation.
  def self.__float_repr(f)
    return "nan" if __nan?(f)
    return (f > 0 ? "inf" : "-inf") if __infinite?(f)
    if f == 0.0
      return (1.0 / f) < 0 ? "-0" : "0"
    end
    s = f.to_s
    sign = ""
    if s[0] == "-"
      sign = "-"
      s = s[1, s.length - 1]
    end
    exp = 0
    epos = s.index("e")
    unless epos.nil?
      exp = s[epos + 1, s.length - epos - 1].to_i
      s = s[0, epos]
    end
    dot = s.index(".")
    int = s[0, dot]
    frac = s[dot + 1, s.length - dot - 1]
    if int == "0"
      z = 0
      z += 1 while frac[z] == "0"
      digits = frac[z, frac.length - z]
      decpt = exp - z
    else
      digits = int + frac
      decpt = int.length + exp
    end
    digits = digits[0, digits.length - 1] while digits.length > 1 && digits[digits.length - 1] == "0"
    digs = digits.length
    if decpt < -3 || decpt > digs
      out = digits[0]
      out += "." + digits[1, digs - 1] if digs > 1
      sign + out + "e" + (decpt - 1).to_s
    elsif decpt > 0
      out = digits[0, decpt]
      out += "." + digits[decpt, digs - decpt] if digs > decpt
      sign + out
    else
      sign + "0." + ("0" * -decpt) + digits
    end
  end

  # A flonum is an immediate in CRuby: equal values are the same object. Its
  # range is exactly the Floats whose binary exponent is in [-255, 256], minus
  # +2**-255 itself, plus +0.0.
  def self.__nan?(f) = f != f

  def self.__infinite?(f)
    d = f - f
    d != d && f == f
  end

  def self.__flonum?(f)
    return false if __nan?(f) || __infinite?(f)
    return (1.0 / f) > 0 if f == 0.0
    lo = 1.0
    255.times { lo /= 2 }
    hi = 1.0
    257.times { hi *= 2 }
    a = f.abs
    a >= lo && a < hi && f != lo
  end

  def self.__w_float(f, st)
    repr = __float_repr(f)
    if __flonum?(f)
      i = st[3][repr]
      unless i.nil?
        __w_byte(64, st)
        __w_long(i, st)
        return
      end
      st[3][repr] = st[2]
      st[2] += 1
    else
      key = "f" + repr
      return __unsupported__("Marshal.dump of a heap Float met twice (CRuby links it by identity)") if st[4][key]
      st[4][key] = true
      st[2] += 1
    end
    __w_byte(102, st) # 'f'
    __w_bytes(repr, st)
  end

  # `l`: a sign, the length in 16-bit words, and the magnitude little-endian.
  def self.__w_bignum(n, st)
    if n >= 4611686018427387904 || n < -4611686018427387904
      key = "l" + n.to_s
      return __unsupported__("Marshal.dump of a Bignum met twice (CRuby links it by identity)") if st[4][key]
      st[4][key] = true
    end
    st[2] += 1
    __w_byte(108, st) # 'l'
    __w_byte(n < 0 ? 45 : 43, st)
    x = n.abs
    bytes = []
    while x > 0
      bytes.push(x % 256)
      x /= 256
    end
    bytes.push(0) if bytes.length.odd?
    __w_long(bytes.length / 2, st)
    bytes.each { |b| __w_byte(b, st) }
  end

  def self.__w_object(obj, st)
    kind = __marshal_kind(obj)
    if kind == :nil
      __w_byte(48, st) # '0'
    elsif kind == :true
      __w_byte(84, st) # 'T'
    elsif kind == :false
      __w_byte(70, st) # 'F'
    elsif kind == :integer
      if obj >= -1073741824 && obj < 1073741824
        __w_byte(105, st) # 'i'
        __w_long(obj, st)
      else
        __w_bignum(obj, st)
      end
    elsif kind == :symbol
      __w_symbol(obj, st)
    elsif kind == :float
      __w_float(obj, st)
    elsif kind.nil?
      __unsupported__("Marshal.dump of a value that is not hook-free (a singleton, a subclass of a core class, native data, or a library class)")
    else
      return if __w_link?(obj, st)
      __w_ref(obj, kind, st)
    end
  end

  def self.__w_ref(obj, kind, st)
    if obj.__program_defines?(:marshal_dump) || obj.__program_defines?(:_dump)
      return __unsupported__("Marshal.dump of an object with a marshal_dump or _dump hook")
    end
    if obj.__program_defines?(:respond_to?) || obj.__program_defines?(:respond_to_missing?) ||
       obj.__program_defines?(:instance_variables) || obj.__program_defines?(:instance_variable_get)
      return __unsupported__("Marshal.dump of an object whose class redefines reflection")
    end
    ivars = obj.instance_variables
    if kind != :object && !ivars.empty?
      return __unsupported__("Marshal.dump of a " + obj.class.to_s + " with instance variables")
    end
    __w_remember(obj, st)
    if kind == :string
      __w_string(obj, st)
    elsif kind == :array
      __w_byte(91, st) # '['
      __w_long(obj.length, st)
      obj.each { |e| __w_object(e, st) }
    elsif kind == :hash
      __w_byte(123, st) # '{'
      __w_long(obj.length, st)
      obj.each do |k, v|
        __w_object(k, st)
        __w_object(v, st)
      end
    elsif kind == :range
      __w_byte(111, st) # 'o'
      __w_symbol(:Range, st)
      __w_long(3, st)
      __w_symbol(:excl, st)
      __w_object(obj.exclude_end?, st)
      __w_symbol(:begin, st)
      __w_object(obj.begin, st)
      __w_symbol(:end, st)
      __w_object(obj.end, st)
    else
      __w_byte(111, st) # 'o'
      __w_symbol(obj.class.name.to_sym, st)
      __w_long(ivars.length, st)
      ivars.each do |name|
        __w_symbol(name, st)
        __w_object(obj.instance_variable_get(name), st)
      end
    end
  end

  def self.__w_string(str, st)
    if str.__binary?
      __w_byte(34, st) # '"'
      __w_bytes(str, st)
      return
    end
    if str.bytes.all? { |b| b < 128 }
      return __unsupported__("Marshal.dump of an ASCII-only String (US-ASCII vs UTF-8 is not tracked)")
    end
    __w_byte(73, st) # 'I'
    __w_byte(34, st)
    __w_bytes(str, st)
    __w_long(1, st)
    __w_symbol(:E, st)
    __w_byte(84, st)
  end

  # ── load ──

  def self.__r_byte(st)
    raise ArgumentError, "marshal data too short" if st[1] >= st[0].length
    b = st[0][st[1]]
    st[1] += 1
    b
  end

  def self.__r_long(st)
    c = __r_byte(st)
    c -= 256 if c > 127
    return 0 if c == 0
    if c > 0
      return c - 5 if c > 4
      x = 0
      c.times { |i| x += __r_byte(st) * (256**i) }
      x
    else
      return c + 5 if c < -4
      n = -c
      x = 0
      n.times { |i| x += __r_byte(st) * (256**i) }
      x - (256**n)
    end
  end

  # The next `len` bytes as an ASCII-8BIT String.
  def self.__r_bytes(st)
    len = __r_long(st)
    raise ArgumentError, "marshal data too short" if st[1] + len > st[0].length
    s = "".b
    len.times do
      s << st[0][st[1]].chr
      st[1] += 1
    end
    s
  end

  def self.__r_entry(obj, st)
    st[2].push(obj)
    obj
  end

  # Reads the instance variables after an `I` record: only the encoding, `E`.
  def self.__r_encoding(str, st)
    n = __r_long(st)
    return __unsupported__("Marshal.load of a String with instance variables") unless n == 1
    name = __r_symbol(st)
    return __unsupported__("Marshal.load of a String in an encoding other than UTF-8 or US-ASCII") unless name == :E
    flag = __r_object(st)
    if flag == true
      str.force_encoding("UTF-8")
    elsif flag == false
      return __unsupported__("Marshal.load of a non-ASCII US-ASCII String") unless str.bytes.all? { |b| b < 128 }
      str.force_encoding("UTF-8")
    else
      __unsupported__("Marshal.load of a String with a non-boolean encoding flag")
    end
  end

  def self.__r_symreal(st, encoded)
    s = __r_bytes(st)
    idx = st[3].length
    st[3].push(nil)
    __r_encoding(s, st) if encoded
    sym = s.to_sym
    st[3][idx] = sym
    sym
  end

  def self.__r_symbol(st)
    t = __r_byte(st)
    if t == 58 # ':'
      __r_symreal(st, false)
    elsif t == 59 # ';'
      __r_symlink(st)
    elsif t == 73 && __r_byte(st) == 58 # 'I' ':'
      __r_symreal(st, true)
    else
      __unsupported__("Marshal.load of a malformed symbol")
    end
  end

  def self.__r_symlink(st)
    i = __r_long(st)
    return __unsupported__("Marshal.load of a bad symbol link") if i < 0 || i >= st[3].length
    st[3][i]
  end

  def self.__path2class(name)
    k = Object
    path = ""
    name.split("::").each do |seg|
      path = path.empty? ? seg : path + "::" + seg
      raise ArgumentError, "undefined class/module " + path unless k.const_defined?(seg, false)
      k = k.const_get(seg, false)
      return __unsupported__("Marshal.load of a class path through a non-module") unless k.is_a?(Module)
    end
    k
  end

  def self.__r_object(st)
    t = __r_byte(st)
    if t == 48 then nil # '0'
    elsif t == 84 then true # 'T'
    elsif t == 70 then false # 'F'
    elsif t == 105 then __r_long(st) # 'i'
    elsif t == 58 then __r_symreal(st, false) # ':'
    elsif t == 59 then __r_symlink(st) # ';'
    elsif t == 64 # '@'
      i = __r_long(st)
      return __unsupported__("Marshal.load of a bad object link") if i < 0 || i >= st[2].length
      st[2][i]
    elsif t == 34 then __r_entry(__r_bytes(st), st) # '"'
    elsif t == 73 # 'I'
      inner = __r_byte(st)
      return __r_symreal(st, true) if inner == 58 # ':' — a Symbol with its encoding
      return __unsupported__("Marshal.load of instance variables on a non-String") unless inner == 34
      str = __r_entry(__r_bytes(st), st)
      __r_encoding(str, st)
      str
    elsif t == 102 # 'f'
      s = __r_bytes(st)
      f = if s == "nan" then Float::NAN
          elsif s == "inf" then Float::INFINITY
          elsif s == "-inf" then -Float::INFINITY
          else s.to_f
          end
      __r_entry(f, st)
    elsif t == 108 # 'l'
      sign = __r_byte(st)
      words = __r_long(st)
      x = 0
      (words * 2).times { |i| x += __r_byte(st) * (256**i) }
      __r_entry(sign == 45 ? -x : x, st)
    elsif t == 91 # '['
      a = __r_entry([], st)
      return __unsupported__("Marshal.load into an Array whose class redefines push") if a.__program_defines?(:push)
      __r_long(st).times { a.push(__r_object(st)) }
      a
    elsif t == 123 # '{'
      h = __r_entry({}, st)
      return __unsupported__("Marshal.load into a Hash whose class redefines []=") if h.__program_defines?(:[]=)
      __r_long(st).times do
        k = __r_object(st)
        # CRuby's rb_hash_aset calls the key's #hash and #eql?. The model's Hash
        # does not dispatch a program's definitions of them, so such a key
        # declines here rather than being filed under the wrong bucket.
        if k.__program_defines?(:hash) || k.__program_defines?(:eql?)
          return __unsupported__("Marshal.load of a Hash key whose class defines hash or eql?")
        end
        h[k] = __r_object(st)
      end
      h
    elsif t == 111 # 'o'
      __r_plain(st)
    elsif t == 85 || t == 117 # 'U', 'u'
      __unsupported__("Marshal.load of a marshal_load or _load record (user hooks are not modeled yet)")
    else
      __unsupported__("Marshal.load of a " + t.chr.inspect + " record")
    end
  end

  def self.__r_plain(st)
    name = __r_symbol(st).to_s
    klass = __path2class(name)
    return __r_range(st) if klass.equal?(Range)
    return __unsupported__("Marshal.load of an instance of " + name + " (not a plain class)") unless __marshal_plain_class?(klass)
    return __unsupported__("Marshal.load of a class that redefines allocate") if klass.__program_defines?(:allocate)
    obj = __r_entry(klass.allocate, st)
    if obj.__program_defines?(:instance_variable_set)
      return __unsupported__("Marshal.load of an object whose class redefines instance_variable_set")
    end
    __r_long(st).times do
      ivar = __r_symbol(st)
      return __unsupported__("Marshal.load of a hidden instance variable") unless ivar.to_s[0] == "@"
      obj.instance_variable_set(ivar, __r_object(st))
    end
    obj
  end

  # CRuby rebuilds a Range from an `o` record through its compat loader: the
  # entry for the record is the finished Range.
  def self.__r_range(st)
    idx = st[2].length
    st[2].push(nil)
    vals = {}
    __r_long(st).times do
      name = __r_symbol(st)
      vals[name] = __r_object(st)
    end
    unless vals.length == 3 && vals.key?(:excl) && vals.key?(:begin) && vals.key?(:end)
      return __unsupported__("Marshal.load of a Range record without excl, begin and end")
    end
    r = Range.new(vals[:begin], vals[:end], vals[:excl])
    st[2][idx] = r
    r
  end
end

# Module's constructor allocates internally; its public allocate name is undefined.
class << Module
  undef_method :allocate
end
