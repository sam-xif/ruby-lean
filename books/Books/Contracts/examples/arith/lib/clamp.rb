# frozen_string_literal: true

require_relative "../../../runtime/contracts"

# Integer helpers with contracts.
module Arith
  extend T::Sig
  extend Contracts

  sig { params(x: Integer, lo: Integer, hi: Integer).returns(Integer) }
  pre { |_x, lo, hi| lo <= hi }
  post { |x, lo, hi, r| lo <= r && r <= hi && (r == x || x < lo || x > hi) }
  def self.clamp(x, lo, hi)
    if x < lo
      lo
    elsif x > hi
      hi
    else
      x
    end
  end
end
