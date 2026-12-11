# frozen_string_literal: true

require_relative "../../../runtime/contracts"

# String arguments: the contract holds for every pair of strings.
module Text
  extend T::Sig
  extend Contracts

  sig { params(s: String, c: String).returns(String) }
  post { |s, c, r| r.length == s.length + (2 * c.length) }
  def self.surround(s, c)
    c + s + c
  end
end
