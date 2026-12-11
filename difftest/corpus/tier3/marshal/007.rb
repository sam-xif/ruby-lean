# Plain objects of program-defined classes: instance variables of every
# modeled kind in definition order, an object with none, a class nested in a
# module, a subclass, objects that refer to each other, and an object that
# holds itself.
module Outer
  class Inner
    def initialize(v)
      @v = v
    end
    attr_reader :v
  end
end

class Node
  attr_accessor :name, :peer, :kids
end

class Leaf < Node
  attr_accessor :weight
end

class Empty; end

o = Outer::Inner.new([1, :two, "three é", 4.5, nil, true, (1..2)])
d = Marshal.dump(o)
p d.bytes
back = Marshal.load(d)
p [back.class, back.v]
e = Marshal.load(Marshal.dump(Empty.new))
p [e.class, e.instance_variables]
a = Node.new
a.name = :a
b = Leaf.new
b.name = :b
b.weight = 2**50
a.peer = b
b.peer = a
a.kids = [b, b]
x = Marshal.load(Marshal.dump(a))
p [x.class, x.peer.class, x.peer.peer.equal?(x), x.kids[0].equal?(x.peer), x.kids[1].equal?(x.peer)]
p [x.instance_variables, x.peer.instance_variables, x.peer.weight]
selfish = Node.new
selfish.peer = selfish
y = Marshal.load(Marshal.dump(selfish))
p y.peer.equal?(y)
