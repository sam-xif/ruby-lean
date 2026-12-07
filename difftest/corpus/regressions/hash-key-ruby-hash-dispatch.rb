# A Hash key whose hash is written in Ruby and whose eql? is Object's. CRuby
# calls hash once per lookup on a non-empty Hash, once per insertion and
# deletion, and once per key of a literal after every key and value has been
# evaluated. The model's Hash used to match the keys without calling hash.
class Key
  def initialize(n)
    @n = n
  end

  def hash
    puts "  hash #{@n}"
    @n
  end
end

a = Key.new(1)
b = Key.new(2)
puts "literal"
h = { a => (puts "  value a"; 1), b => (puts "  value b"; 2) }
puts "[]"
p h[a], h[Key.new(3)], {}[a]
puts "key?"
p h.key?(b), h.include?(a), h.member?(Key.new(9)), h.has_key?(a)
puts "fetch"
p h.fetch(a), h.fetch(Key.new(4), 0)
begin
  h.fetch(Key.new(5))
rescue KeyError
  puts "  KeyError"
end
puts "[]="
h[Key.new(6)] = 3
h[a] = 7
p h.size
puts "delete"
p h.delete(a), h.delete(Key.new(7)), {}.delete(a)
puts "frozen"
f = { a => 1 }.freeze
begin
  f[b] = 1
rescue FrozenError
  puts "  FrozenError"
end
puts "Marshal"
m = Marshal.load(Marshal.dump({ a => 1, 5 => b }))
p m.size, m.keys.map(&:class)
