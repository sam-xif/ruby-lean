# Floats: values CRuby holds as flonums (immediates, linked by value when
# repeated) and values outside the flonum range, written once each; whole
# numbers, which marshal.c writes without a fraction; negative values; and the
# links a repeated flonum leaves in the object table.
fs = [0.0, 1.0, -1.0, 100.0, 1.0e15, 1.0e16, 1.5, -2.75, 0.1, 1.0 / 3, 6.02e23,
      1.0e-80, 1.0e300, -3.0e-200, 2.0**-255, 2.0**256]
fs.each do |f|
  d = Marshal.dump(f)
  p [f, d.bytes, Marshal.load(d) == f]
end
x = 0.25
arr = [x, 1, x, 2, x, 0.25]
d = Marshal.dump(arr)
p d.bytes
p Marshal.load(d)
