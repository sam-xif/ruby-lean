# Arrays: empty, long enough for a two-byte length, deeply nested, and with
# shared and cyclic structure at several depths. Shared sub-Arrays come back as
# one object; a cycle comes back as a cycle.
p Marshal.dump([]).bytes
big = (0...300).to_a
p Marshal.load(Marshal.dump(big)) == big
deep = []
cur = deep
40.times do |i|
  nxt = [i]
  cur.push(nxt)
  cur = nxt
end
d = Marshal.dump(deep)
p d.bytes.length
p Marshal.load(d) == deep
inner = [1, 2]
outer = [inner, [inner, [inner]], inner]
back = Marshal.load(Marshal.dump(outer))
p [back[0].equal?(back[1][0]), back[0].equal?(back[1][1][0]), back[0].equal?(back[2])]
a = [1]
b = [a]
a.push(b)
c = Marshal.load(Marshal.dump([a, b]))
p [c[0][1].equal?(c[1]), c[1][0].equal?(c[0])]
self_ref = [0]
self_ref.push(self_ref)
self_ref.push([self_ref])
r = Marshal.load(Marshal.dump(self_ref))
p [r[1].equal?(r), r[2][0].equal?(r)]
