# Integers at every boundary of marshal.c's `w_long` and of the fixnum range:
# the one-byte forms (0, 1..122, -123..-1), each multi-byte length, the 31-bit
# limit where `i` gives way to `l` (`w_bigfixnum`), the fixnum limit where a
# Bignum begins, and Bignums of odd and even byte lengths.
ns = [0, 1, -1, 4, 5, -4, -5, 122, 123, -123, -124, 255, 256, -256, -257,
      65_535, 65_536, -65_536, -65_537, 2**24 - 1, 2**24, -(2**24), -(2**24) - 1,
      2**30 - 1, 2**30, -(2**30), -(2**30) - 1, 2**31, -(2**31), 2**32 + 7,
      2**48, -(2**48) - 3, 2**62 - 1, -(2**62), 2**62, -(2**62) - 1, 2**64,
      -(2**64) + 1, 2**72 + 2**8, 3**50, -(7**40)]
ns.each do |n|
  d = Marshal.dump(n)
  back = Marshal.load(d)
  p [n, d.bytes, back == n, back.class]
end
