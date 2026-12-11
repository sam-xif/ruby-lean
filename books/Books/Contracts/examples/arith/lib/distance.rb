# frozen_string_literal: true

require_relative "../../../runtime/contracts"

# The distance between two integers.
class Distance
  extend T::Sig
  extend Contracts

  sig { params(a: Integer, b: Integer).returns(Integer) }
  post { |a, b, d| d >= 0 && (d == a - b || d == b - a) }
  def between(a, b)
    a > b ? a - b : b - a
  end
end
