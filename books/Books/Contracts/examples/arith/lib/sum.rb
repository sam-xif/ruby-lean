# frozen_string_literal: true

require_relative "clamp"

# Integer helpers with contracts.
module Arith
  extend T::Sig
  extend Contracts

  sig { params(n: Integer).returns(Integer) }
  pre { |n| n >= 0 }
  post { |n, total| 2 * total == n * (n + 1) }
  def self.sum_to(n)
    total = 0
    i = 0
    while i < n
      invariant { 2 * total == i * (i + 1) && i <= n }
      i += 1
      total += i
    end
    total
  end
end
