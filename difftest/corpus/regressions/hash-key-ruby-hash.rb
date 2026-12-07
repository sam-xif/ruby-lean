# A Hash key whose class defines hash and eql? in Ruby. CRuby calls them to file
# and find the key, and prints from inside them. The model's Hash matched keys
# without calling either, so the lookup below answered nil instead of :a.
class Key
  attr_reader :n

  def initialize(n)
    @n = n
  end

  def hash
    puts "hash #{n}"
    n
  end

  def eql?(other)
    puts "eql? #{n} #{other.n}"
    other.is_a?(Key) && n == other.n
  end
end

h = { Key.new(1) => :a }
p h[Key.new(1)]
h[Key.new(2)] = :b
p h.key?(Key.new(2))
p h.delete(Key.new(1))
p Marshal.load(Marshal.dump(h)).size
