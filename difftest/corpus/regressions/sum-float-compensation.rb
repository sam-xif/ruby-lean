# CRuby's `sum` uses Kahan-Babuska balancing compensated summation once a
# Float enters a numeric sum (`rb_ary_sum` in array.c, `sum_iter_Kahan_Babuska`
# in enum.c), not pairwise addition. The compensated sum also decides the
# non-finite cases: opposite infinities cancel to NaN, and a finite correction
# that overflowed against an infinite sum turns the answer into NaN too.

# Native Array#sum (no block).
p [0.1, 0.2, 0.3].sum
p [1e16, 1.0, -1e16].sum
p [1e100, 1.0, -1e100, 1.0].sum
p [1e308, 1e308].sum
p [Float::INFINITY, 1.0].sum
p [Float::INFINITY, -Float::INFINITY].sum
p [Float::NAN, 1.0].sum
p [1.0, Float::NAN, Float::INFINITY].sum
p [-0.0].sum

# Integer elements stay exact until the first Float switches the path.
p [1, 2.0, 3].sum
p [1, 2, 3].sum
p [10**30, 1.0, -(10**30)].sum
p [].sum

# The block form falls to Enumerable#sum and takes the same compensated path.
p [0.1, 0.2, 0.3].sum { |x| x }
p (1..3).sum { |x| x * 0.1 }
