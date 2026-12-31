# CRuby's Enumerable#flat_map uses rb_check_array_type (enum.c:678): a block
# result answering to_ary is spliced into the result, an absent or nil
# conversion keeps the value itself, and a non-Array to_ary answer raises.
class Box
  def initialize(x) = @x = x
  def to_ary = @x
end
class NilBox
  def to_ary = nil
end
class BadBox
  def to_ary = 7
end

p [1, 2].flat_map { |x| Box.new([x, x]) }
n = NilBox.new
p [1].flat_map { |x| n }.map { |v| v.equal?(n) }
begin
  [1].flat_map { |x| BadBox.new }
rescue => e
  p [e.class, e.message]
end
