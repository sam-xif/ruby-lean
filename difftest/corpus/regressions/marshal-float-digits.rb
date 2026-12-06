# A Float is written as its shortest round-trip digits in marshal.c's layout:
# plain (`123.456`, `0.0001`), or one leading digit and an exponent when the
# decimal point falls more than three places left of the digits or past their
# end (`1e-5`, `1e2`, `2.5e-10`). Reading it back is `strtod`, which rounds
# once; a load that rounded the fraction and the exponent separately came back
# one unit in the last place off for some of these (`1.0000000000000003e-10`).
#
# Powers of ten in both directions, thirds, sevenths and ninths at three
# magnitudes, values near the ends of the double range, and pseudo-random
# Floats over forty decades.

fs = []
x = 1.0
40.times { fs.push(x); x /= 10 }
x = 1.0
40.times { fs.push(x); x *= 10 }
[3.0, 7.0, 9.0, 11.0, 13.0].each { |d| fs.push(1.0 / d); fs.push(-100.0 / d); fs.push(123456.0 / d) }
fs.push(0.5, 0.25, 1234.5, 0.001234, 0.0001234, 0.00001234, 9007199254740993.0,
        1.7976931348623157e+300, 5.0e-300, 4.9e-324 * 3)
r = Random.new(42)
30.times { fs.push(r.rand * (10.0**((r.rand * 40).floor - 20))) }
fs.each do |f|
  d = Marshal.dump(f)
  p [d.bytes, Marshal.load(d) == f]
end
p Marshal.dump(fs).bytes.length
