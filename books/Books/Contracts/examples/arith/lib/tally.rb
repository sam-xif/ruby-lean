# frozen_string_literal: true

require_relative "../../../runtime/contracts"

# Doubles a number and records it: a method that changes an object it did not
# allocate, and says so.
module Tally
  extend T::Sig
  extend Contracts

  LOG = []

  sig { params(x: Integer).returns(Integer) }
  modifies { |_x| [Tally::LOG] }
  post { |x, r| r == 2 * x }
  def self.double_and_log(x)
    LOG.push(x)
    x * 2
  end
end
