# The object table counts more than the objects it can link to: an Integer that
# CRuby holds as a fixnum but writes as `l` (`w_bigfixnum`) takes an index, as
# does each Float, and Symbols take none. The `@` links after them must count
# the same way on both sides.
s = "obj é"
data = [2**40, s, 1.5, s, :sym, 2**41, s, 0.5, s, [s]]
d = Marshal.dump(data)
p d.bytes
back = Marshal.load(d)
p back == data
p [back[1].equal?(back[3]), back[3].equal?(back[6]), back[6].equal?(back[8]), back[8].equal?(back[9][0])]
