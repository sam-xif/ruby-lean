# `Marshal.dump` then `Marshal.load` over every value the model marshals
# without user code: nil, booleans, Integers on both sides of the fixnum
# boundary (`i` and `l` records), Floats (one repeated, so it is written as an
# `@` link), Symbols (one repeated, so `;`), a UTF-8 String (`I` with `E` true),
# an ASCII-8BIT String with a high byte, nested Arrays, a Hash, Ranges and a
# plain object of a program-defined class holding another.
#
# The dumped bytes are printed whole, so every tag, length and table index is
# compared with CRuby, and then each restored value. Shared structure comes back
# shared and a cyclic Array comes back cyclic, through the object table.

class Point
  attr_reader :x, :y

  def initialize(x, y)
    @x = x
    @y = y
  end
end

data = [nil, true, false, 0, 122, -124, 255, 2**31, -(2**40), 1.5, 1.5, 0.1, 100.0, 2.5e-10,
        :sym, :sym, "héllo", ("raw".b << 255.chr), [1, [2, 3]], { a: 1, b: [:c] }, (1..3), (2...),
        Point.new(1, Point.new(:z, nil))]
bytes = Marshal.dump(data)
p bytes.bytes
back = Marshal.load(bytes)
p back.length
back[0, 17].each { |v| p v }
p back[17].bytes
back[18, 4].each { |v| p v }
pt = back.last
p [pt.class, pt.x, pt.y.class, pt.y.x, pt.y.y]

shared = [1].push(2)
pair = Marshal.load(Marshal.dump([shared, shared]))
p pair[0].equal?(pair[1])

cyc = []
cyc.push(cyc)
c2 = Marshal.load(Marshal.dump(cyc))
p c2[0].equal?(c2)

p Marshal.load(Marshal.dump(:"ünï")) == :"ünï"
