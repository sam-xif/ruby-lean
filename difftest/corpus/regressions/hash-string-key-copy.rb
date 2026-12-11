# A Hash stores a new unfrozen String key as a frozen copy (CRuby's
# rb_hash_key_str), so mutating the original afterwards does not move the entry.
k = "clé"
h = { k => 1 }
p [h.keys[0].frozen?, h.keys[0].equal?(k), k.frozen?]

k = +"key"
h = {}
h[k] = 2
p [h.keys[0].frozen?, h.keys[0].equal?(k), h.keys[0] == k]

h = {}
p h.store(k, 3)
p [h.keys[0].frozen?, h.keys[0].equal?(k), h]

k << "!"
p [k, h, h["key"], h["key!"]]

# An already-frozen String is stored as it is.
f = "fz".freeze
h = { f => 1 }
g = {}
g[f] = 2
g.store(f, 3)
p [h.keys[0].equal?(f), g.keys[0].equal?(f), g]

# An existing key keeps its object; only the value changes.
h = { "a" => 1 }
a0 = h.keys[0]
k2 = +"a"
h[k2] = 2
h.store(+"a", 3)
p [h.keys[0].equal?(a0), h.keys[0].equal?(k2), h]

# A duplicated key in a literal keeps the first copy and the last value.
k3 = +"x"
h = { k3 => 1, k3 => 2 }
p [h, h.keys[0].frozen?, h.keys[0].equal?(k3)]

# Non-String keys are untouched.
s = [1]
h = { s => 1 }
h[:sym] = 2
p [h.keys[0].equal?(s), h.keys[0].frozen?, h]

# Hashes built through []=: keyword arguments, to_h, named captures.
def kw(**o) = o
def pos(o) = o
p [kw(k => 1).keys[0].frozen?, pos(k => 1).keys[0].frozen?]
p [[k, 1]].to_h.keys[0].frozen?
p(/(?<n>a)/.match("a").named_captures.keys[0].frozen?)
