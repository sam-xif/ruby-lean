# CRuby converts Enumerable#take/#drop sizes with rb_num2long (enum.c:3570,
# enum.c:3659; Array overrides at array.c:7774, array.c:7836).
class ToInt
  def to_int = 2
end

side = []
class Tracking
  include Enumerable
  def initialize(log) = @log = log
  def each
    @log << :each
    yield 1
  end
end

values = [0, 1.9, ToInt.new, -1, -1.9, nil, "2", 2**63]
[[1, 2, 3], (1..3), { a: 1, b: 2 }, Tracking.new(side)].each do |o|
  label = o.class == Tracking ? "Tracking" : o.class.to_s
  values.each_with_index do |n, i|
    [:take, :drop].each do |m|
      begin
        p [label, m, i, o.public_send(m, n)]
      rescue => e
        p [label, m, i, e.class, e.message]
      end
    end
  end
end
p side
