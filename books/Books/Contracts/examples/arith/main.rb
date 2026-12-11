# frozen_string_literal: true

# Eight contracts over seven files. `bin/prove-contracts` proves them; run under
# CRuby, the contracts are checked on every call.
require "sorbet-runtime"
require_relative "../../runtime/contracts"
require_relative "lib/clamp"
require_relative "lib/sum"
require_relative "lib/distance"
require_relative "lib/tally"
require_relative "lib/text"
require_relative "lib/geometry"

puts Arith.clamp(5, 0, 3)
puts Arith.sum_to(10)
puts Distance.new.between(3, 8)
puts Tally.double_and_log(21)
puts Text.surround("ruby", "*")
puts Geometry.dot(Point.new(1, 2), Point.new(3, 4))
puts Geometry.length_squared(Segment.new(Point.new(0, 0), Point.new(3, 4)))
puts Geometry.shift(Point.new(1, 2), 5).x
