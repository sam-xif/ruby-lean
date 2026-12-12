# frozen_string_literal: true

# Contracts with Array[Integer] arguments. Each is stated with the type-soundness
# book's denM (Books/Contracts/Denotation.lean): for every array of integers, of
# any length.
require "sorbet-runtime"
require_relative "../../runtime/contracts"

module Lists
  extend T::Sig
  extend Contracts

  # Pushes `x`; the postcondition runs after the call, so it sees the push.
  sig { params(arr: T::Array[Integer], x: Integer).returns(T::Array[Integer]) }
  post { |a, x, r| r.equal?(a) && a.last == x }
  def self.add(arr, x)
    arr.push(x)
  end

  sig { params(arr: T::Array[Integer]).returns(Integer) }
  post { |a, r| r == a.length }
  def self.size(arr)
    arr.length
  end

  # False: the empty array has no first element, so `first` returns nil, which
  # is not an Integer.
  sig { params(arr: T::Array[Integer]).returns(Integer) }
  post { |_a, _r| true }
  def self.first(arr)
    arr.first
  end
end
