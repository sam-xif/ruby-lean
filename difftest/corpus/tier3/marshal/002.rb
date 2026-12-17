# The symbol table: each Symbol is written once with `:` and then as a `;`
# link counting from zero. Past 122 distinct Symbols the link index needs a
# two-byte `w_long`. Symbols are not in the object table, so they do not shift
# the `@` indices of the objects after them. A UTF-8 Symbol is written with its
# encoding.
syms = (0...130).map { |i| ("s" + i.to_s).to_sym }
data = syms + syms.reverse + [:"ünï", :"ünï", :done]
d = Marshal.dump(data)
p d.bytes.length
p d.bytes[d.bytes.length - 40, 40]
back = Marshal.load(d)
p back == data
p back.uniq.length
s = "shared é"
mixed = [:a, s, :b, s, :a, :b, s]
d2 = Marshal.dump(mixed)
p d2.bytes
back2 = Marshal.load(d2)
p [back2[1].equal?(back2[3]), back2[3].equal?(back2[6]), back2 == mixed]
