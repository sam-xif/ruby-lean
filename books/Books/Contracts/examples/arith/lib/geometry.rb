# frozen_string_literal: true

require_relative "../../../runtime/contracts"

# A point in the plane. A contract quantifies over every Point that
# `Point.new(x, y)` builds, by the sig on `initialize`.
class Point
  extend T::Sig

  sig { params(x: Integer, y: Integer).void }
  def initialize(x, y)
    @x = x
    @y = y
  end

  def x = @x
  def y = @y

  def move_x(dx)
    @x += dx
    self
  end
end

# A segment between two points: built from objects that are built in turn.
class Segment
  extend T::Sig

  sig { params(from: Point, to: Point).void }
  def initialize(from, to)
    @from = from
    @to = to
  end

  def from = @from
  def to = @to
end

# Contracts whose arguments are objects.
module Geometry
  extend T::Sig
  extend Contracts

  sig { params(p: Point, q: Point).returns(Integer) }
  post { |p, q, r| r == (q.x * p.x) + (q.y * p.y) }
  def self.dot(p, q)
    (p.x * q.x) + (p.y * q.y)
  end

  sig { params(s: Segment).returns(Integer) }
  post { |_s, r| r >= 0 }
  def self.length_squared(s)
    dx = s.to.x - s.from.x
    dy = s.to.y - s.from.y
    (dx * dx) + (dy * dy)
  end

  sig { params(p: Point, dx: Integer).returns(Point) }
  modifies { |p, _dx| [p] }
  post { |p, _dx, r| r.equal?(p) }
  def self.shift(p, dx)
    p.move_x(dx)
  end
end
