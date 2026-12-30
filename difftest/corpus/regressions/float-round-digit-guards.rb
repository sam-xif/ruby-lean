# CRuby's flo_round, rb_float_floor and rb_float_ceil apply
# float_round_overflow (numeric.c:2502) and float_round_underflow
# (numeric.c:2530) before scaling when ndigits > 0: overflow returns the
# receiver untouched, and underflow returns positive 0.0 on the sign paths
# that reach their early zero return (:2016, :2224, :2489).
p 1.5.round(30)
p 123.456.floor(30)
p 1.5.ceil(400)
p 1.5.truncate(400)
p 1e308.round(14)
p 1e-20.floor(309)
p(-1e-20.ceil(10))
p(-1e-20.round(10))
p 2.2250738585072014e-308.floor(400)
