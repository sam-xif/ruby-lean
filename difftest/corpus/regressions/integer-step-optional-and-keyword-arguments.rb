# CRuby's Integer#step is Numeric#step: `step(to = nil, by = 1)` with
# `to:`/`by:` keyword forms (numeric.c:2998, num_step_extract_args at 2831).
# The model required two positional arguments, so `1.step(3) { ... }` raised
# ArgumentError where CRuby yields 1, 2, 3 and returns 1.

out = []
p [1.step(3) { |i| out << i }, out]
p [1.step(3, 2) { |i| out << i }, out]
p [5.step(1, -2) { |i| out << i }, out]
p [5.step(1) { |i| out << i }, out]
p [1.step(to: 3) { |i| out << i }, out]
p [1.step(by: 2, to: 5) { |i| out << i }, out]
p [1.step(3, by: 2) { |i| out << i }, out]
p [1.step(3, by: nil) { |i| out << i }, out]

# An explicit nil limit is endless; the block stops it.
p [1.step(nil, 2) { |i| out << i; break if i > 4 }, out]

# Wrong shapes the C implementation rejects before iterating.
begin
  p [1.step(3, 0) { |i| out << i }, out]
rescue ArgumentError, TypeError => e
  p [e.class, e.message]
end
begin
  p [1.step(3, nil) { |i| out << i }, out]
rescue ArgumentError, TypeError => e
  p [e.class, e.message]
end
begin
  p [1.step(1, to: 3) { |i| out << i }, out]
rescue ArgumentError, TypeError => e
  p [e.class, e.message]
end
begin
  p [1.step(3, 2, by: 3) { |i| out << i }, out]
rescue ArgumentError, TypeError => e
  p [e.class, e.message]
end
begin
  p [1.step(3, 2, 1) { |i| out << i }, out]
rescue ArgumentError, TypeError => e
  p [e.class, e.message]
end
