# frozen_string_literal: true

# Contracts whose arguments are objects. The type checker
# (`Books/TypeSoundness/`) accepts this program, and the fields it proves
# `initialize` sets give each object argument's type.
require "sorbet-runtime"
require_relative "../../runtime/contracts"

# A point in the plane.
class Point
  extend T::Sig

  sig { params(x: Integer, y: Integer).void }
  def initialize(x, y)
    @x = x
    @y = y
  end

  sig { returns(Integer) }
  def x = @x

  sig { returns(Integer) }
  def y = @y
end

# Contracts over points.
module Plane
  extend T::Sig
  extend Contracts

  sig { params(p: Point, q: Point).returns(Integer) }
  post { |p, q, r| r == (q.x * p.x) + (q.y * p.y) }
  def self.dot(p, q)
    (p.x * q.x) + (p.y * q.y)
  end
end

puts Plane.dot(Point.new(1, 2), Point.new(3, 4))
