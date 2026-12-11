# frozen_string_literal: true

# Three contracts over two files. `bin/prove-contracts` proves them; run under
# CRuby, the contracts are checked on every call.
require "sorbet-runtime"
require_relative "../../runtime/contracts"
require_relative "lib/clamp"
require_relative "lib/sum"
require_relative "lib/distance"

puts Arith.clamp(5, 0, 3)
puts Arith.sum_to(10)
puts Distance.new.between(3, 8)
