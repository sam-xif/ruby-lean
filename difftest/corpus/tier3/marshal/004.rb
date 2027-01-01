# Hashes: empty, insertion order kept, Symbol, Integer, String, Array and Hash
# keys, nested Hashes, and a large Hash whose length needs a two-byte long.
p Marshal.dump({}).bytes
h = { z: 1, a: 2, m: [3, { n: 4 }] }
d = Marshal.dump(h)
p d.bytes
back = Marshal.load(d)
p back, back.keys
k = "clé"
mixed = { 1 => :one, k => [k], [1, 2] => "pair é", { x: 1 } => nil, -(2**40) => 2.5 }
back = Marshal.load(Marshal.dump(mixed))
p back.length == mixed.length
p back.keys.map(&:class)
p back.to_a
big = {}
200.times { |i| big[i] = i * i }
b2 = Marshal.load(Marshal.dump(big))
p [b2.size, b2[199], b2.keys == big.keys]
