# CRuby's Range#cover? uses r_less (range.c:201): it calls `<=>` on the
# endpoint and treats a nil result as "not covered". The prelude compared with
# `<`/`<=` dispatched on the argument, raising on nil and on non-comparable
# values, and on a range whose endpoint defines `<=>` but the argument does not.

class Box
  def <=>(other) = other.is_a?(Box) ? 0 : nil
end
p((Box.new..Box.new).cover?(1))

r = 1..3
[nil, "x", :a, 2.5, 2].each { |v| p [v, r.cover?(v), r === v, r.include?(v)] }
p (1...3).cover?(3)
p (1...3).cover?(2)
