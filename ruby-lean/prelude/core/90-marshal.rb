# frozen_string_literal: true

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
#
# The code follows CRuby's marshal.c (4.0.5) so the two can be read side by
# side. A method named after a C function (`__w_long`, `__r_symlink`,
# `__path2class`) models that function; every other method says which part of
# which function it models. The record bytes are commented with marshal.c's
# `TYPE_` names: they are not constants here, because `Marshal.constants` is
# CRuby's (`MAJOR_VERSION` and `MINOR_VERSION` only).
module Marshal
  MAJOR_VERSION = 4
  MINOR_VERSION = 8

  # marshal.c: `marshal_dump`, then `rb_marshal_dump_limited`.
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

  # marshal.rb: `Marshal.load`, then marshal.c: `rb_marshal_load_with_proc`.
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

  # marshal.c: `w_byte`.
  def self.__w_byte(b, st) = st[0] << b.chr

  # marshal.c: `w_long`. 0; 1..122 as n+5; -123..-1 as n-5; otherwise a byte count (negated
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

  # marshal.c: `w_bytes`.
  def self.__w_bytes(str, st)
    raw = str.b
    __w_long(raw.bytes.length, st)
    st[0] << raw
  end

  # marshal.c: `w_remember`. A new entry in the object table, which `@` links
  # count into.
  def self.__w_remember(obj, st)
    st[1].push([obj, st[2]])
    st[2] += 1
  end

  # marshal.c: the `st_lookup(arg->data, ...)` at the head of `w_object`'s
  # branch for heap objects, which writes a `TYPE_LINK` to an object already seen.
  def self.__w_link?(obj, st)
    st[1].each do |pair|
      if pair[0].equal?(obj)
        __w_byte(64, st) # TYPE_LINK
        __w_long(pair[1], st)
        return true
      end
    end
    false
  end

  # marshal.c: `w_symbol`, with `w_encivar` for a non-ASCII name.
  def self.__w_symbol(sym, st)
    i = st[5].index(sym)
    unless i.nil?
      __w_byte(59, st) # TYPE_SYMLINK
      __w_long(i, st)
      return
    end
    s = sym.to_s
    ascii = s.bytes.all? { |b| b < 128 }
    return __unsupported__("Marshal.dump of a Symbol in ASCII-8BIT") if !ascii && s.__binary?
    __w_byte(73, st) unless ascii # TYPE_IVAR
    __w_byte(58, st) # TYPE_SYMBOL
    __w_bytes(s, st)
    st[5].push(sym)
    return if ascii
    __w_long(1, st)
    __w_symbol(:E, st)
    __w_byte(84, st) # TYPE_TRUE
  end

  # marshal.c: the digits `w_float` writes. The shortest round-trip digits, written plainly or with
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

  # Whether CRuby holds `f` as a flonum (`FLONUM_P`), an immediate with no identity,
  # rather than as a heap Float.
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

  # marshal.c: `w_object`'s Float cases, the `FLONUM_P` branch and `T_FLOAT`,
  # around `w_float`.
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
    __w_byte(102, st) # TYPE_FLOAT
    __w_bytes(repr, st)
  end

  # marshal.c: `w_bigfixnum` for an Integer that CRuby holds as a fixnum but that
  # does not fit in 31 bits, and `w_object`'s `T_BIGNUM` case for one beyond the
  # fixnum range. `TYPE_BIGNUM`: a sign, the length in 16-bit words, and the
  # magnitude little-endian.
  def self.__w_bignum(n, st)
    if n >= 4611686018427387904 || n < -4611686018427387904
      key = "l" + n.to_s
      return __unsupported__("Marshal.dump of a Bignum met twice (CRuby links it by identity)") if st[4][key]
      st[4][key] = true
    end
    st[2] += 1
    __w_byte(108, st) # TYPE_BIGNUM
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

  # marshal.c: `w_object`.
  def self.__w_object(obj, st)
    kind = __marshal_kind(obj)
    if kind == :nil
      __w_byte(48, st) # TYPE_NIL
    elsif kind == :true
      __w_byte(84, st) # TYPE_TRUE
    elsif kind == :false
      __w_byte(70, st) # TYPE_FALSE
    elsif kind == :integer
      if obj >= -1073741824 && obj < 1073741824
        __w_byte(105, st) # TYPE_FIXNUM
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

  # marshal.c: the rest of `w_object` for a heap object: the hook checks
  # (`marshal_dump`, `_dump`), `w_remember`, and the switch on the object's type.
  # A plain object is `T_OBJECT` with `w_objivar`.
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
      __w_byte(91, st) # TYPE_ARRAY
      __w_long(obj.length, st)
      obj.each { |e| __w_object(e, st) }
    elsif kind == :hash
      __w_byte(123, st) # TYPE_HASH
      __w_long(obj.length, st)
      obj.each do |k, v|
        __w_object(k, st)
        __w_object(v, st)
      end
    elsif kind == :range
      __w_byte(111, st) # TYPE_OBJECT
      __w_symbol(:Range, st)
      __w_long(3, st)
      __w_symbol(:excl, st)
      __w_object(obj.exclude_end?, st)
      __w_symbol(:begin, st)
      __w_object(obj.begin, st)
      __w_symbol(:end, st)
      __w_object(obj.end, st)
    else
      __w_byte(111, st) # TYPE_OBJECT
      __w_symbol(obj.class.name.to_sym, st)
      __w_long(ivars.length, st)
      ivars.each do |name|
        __w_symbol(name, st)
        __w_object(obj.instance_variable_get(name), st)
      end
    end
  end

  # marshal.c: `w_object`'s `T_STRING` case, with the `TYPE_IVAR` wrapper and the
  # `E` instance variable that `w_encoding` writes.
  def self.__w_string(str, st)
    if str.__binary?
      __w_byte(34, st) # TYPE_STRING
      __w_bytes(str, st)
      return
    end
    if str.bytes.all? { |b| b < 128 }
      return __unsupported__("Marshal.dump of an ASCII-only String (US-ASCII vs UTF-8 is not tracked)")
    end
    __w_byte(73, st) # TYPE_IVAR
    __w_byte(34, st)
    __w_bytes(str, st)
    __w_long(1, st)
    __w_symbol(:E, st)
    __w_byte(84, st)
  end

  # ── load ──

  # marshal.c: `r_byte`.
  def self.__r_byte(st)
    raise ArgumentError, "marshal data too short" if st[1] >= st[0].length
    b = st[0][st[1]]
    st[1] += 1
    b
  end

  # marshal.c: `r_long`.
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

  # marshal.c: `r_bytes`. The next `len` bytes as an ASCII-8BIT String.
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

  # marshal.c: `r_entry`.
  def self.__r_entry(obj, st)
    st[2].push(obj)
    obj
  end

  # marshal.c: `r_ivar`, reading the instance variables after a `TYPE_IVAR`
  # record, and `r_ivar_encoding`. Only the encoding, `E`, is modeled.
  def self.__r_ivar(str, st)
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

  # marshal.c: `r_symreal`.
  def self.__r_symreal(st, encoded)
    s = __r_bytes(st)
    idx = st[3].length
    st[3].push(nil)
    __r_ivar(s, st) if encoded
    sym = s.to_sym
    st[3][idx] = sym
    sym
  end

  # marshal.c: `r_symbol`.
  def self.__r_symbol(st)
    t = __r_byte(st)
    if t == 58 # TYPE_SYMBOL
      __r_symreal(st, false)
    elsif t == 59 # TYPE_SYMLINK
      __r_symlink(st)
    elsif t == 73 && __r_byte(st) == 58 # TYPE_IVAR, TYPE_SYMBOL
      __r_symreal(st, true)
    else
      __unsupported__("Marshal.load of a malformed symbol")
    end
  end

  # marshal.c: `r_symlink`.
  def self.__r_symlink(st)
    i = __r_long(st)
    return __unsupported__("Marshal.load of a bad symbol link") if i < 0 || i >= st[3].length
    st[3][i]
  end

  # marshal.c: `path2class`.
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

  # marshal.c: `r_object`, which is `r_object_for`'s switch on the record type.
  def self.__r_object(st)
    t = __r_byte(st)
    if t == 48 then nil # TYPE_NIL
    elsif t == 84 then true # TYPE_TRUE
    elsif t == 70 then false # TYPE_FALSE
    elsif t == 105 then __r_long(st) # TYPE_FIXNUM
    elsif t == 58 then __r_symreal(st, false) # TYPE_SYMBOL
    elsif t == 59 then __r_symlink(st) # TYPE_SYMLINK
    elsif t == 64 # TYPE_LINK
      i = __r_long(st)
      return __unsupported__("Marshal.load of a bad object link") if i < 0 || i >= st[2].length
      st[2][i]
    elsif t == 34 then __r_entry(__r_bytes(st), st) # TYPE_STRING
    elsif t == 73 # TYPE_IVAR
      inner = __r_byte(st)
      return __r_symreal(st, true) if inner == 58 # TYPE_SYMBOL: a Symbol with its encoding
      return __unsupported__("Marshal.load of instance variables on a non-String") unless inner == 34
      str = __r_entry(__r_bytes(st), st)
      __r_ivar(str, st)
      str
    elsif t == 102 # TYPE_FLOAT
      s = __r_bytes(st)
      f = if s == "nan" then Float::NAN
          elsif s == "inf" then Float::INFINITY
          elsif s == "-inf" then -Float::INFINITY
          else s.to_f
          end
      __r_entry(f, st)
    elsif t == 108 # TYPE_BIGNUM
      sign = __r_byte(st)
      words = __r_long(st)
      x = 0
      (words * 2).times { |i| x += __r_byte(st) * (256**i) }
      __r_entry(sign == 45 ? -x : x, st)
    elsif t == 91 # TYPE_ARRAY
      a = __r_entry([], st)
      return __unsupported__("Marshal.load into an Array whose class redefines push") if a.__program_defines?(:push)
      __r_long(st).times { a.push(__r_object(st)) }
      a
    elsif t == 123 # TYPE_HASH
      h = __r_entry({}, st)
      return __unsupported__("Marshal.load into a Hash whose class redefines []=") if h.__program_defines?(:[]=)
      __r_long(st).times do
        k = __r_object(st)
        v = __r_object(st)
        if k.__ruby_hash_key? then h.__hash_store(k, v) else h[k] = v end
      end
      h
    elsif t == 111 # TYPE_OBJECT
      __r_plain(st)
    elsif t == 85 || t == 117 # TYPE_USRMARSHAL, TYPE_USERDEF
      __unsupported__("Marshal.load of a marshal_load or _load record (user hooks are not modeled yet)")
    else
      __unsupported__("Marshal.load of a " + t.chr.inspect + " record")
    end
  end

  # marshal.c: `r_object_for`'s `TYPE_OBJECT` case: `path2class`,
  # `obj_alloc_by_klass`, and the instance variables through `r_ivar`'s loop.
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

  # marshal.c: `r_fixup_compat` with Range's compat loader (`range_loader` in
  # range.c). CRuby rebuilds a Range from a `TYPE_OBJECT` record through it: the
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
