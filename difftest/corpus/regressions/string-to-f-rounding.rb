# `String#to_f` is `strtod`: the decimal value rounded once to the nearest
# double, ties to even. The model rounded the integer part, the fraction (a
# quotient by a power of ten) and the exponent (another product or quotient)
# separately, so `"1.0000000000000003e-10".to_f` came back as
# 1.0000000000000002e-10. The cases cover subnormals and the rounding boundary
# below the smallest one, the largest double, integers past 2**53 (halfway
# cases), long digit strings, and the lenient prefix rules (sign, leading dot,
# underscores, a trailing non-number).

%w[0 -0 .5 -.5 1. 1e 1e+ abc 12abc 1_000.5 1__0 _1 0.1 0.30000000000000004 4.9e-324 5e-324
   2.4703282292062328e-324 2.4703282292062327e-324 2.2250738585072011e-308
   2.2250738585072014e-308 1.7976931348623157e308 9007199254740993 9007199254740995
   123456789012345678901234567890 0.000000000000000000001 1e-400 1e22 1e23
   8.98846567431158e307 3.141592653589793 2.718281828459045e0 1E5 1e05 00012.50
   1.0000000000000003e-10 1.0000000000000002e-13].each do |s|
  f = s.to_f
  p [s, f]
end
p "  \t 7.25xyz".to_f, "+3.5".to_f
