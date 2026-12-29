# CRuby's flo_round, rb_float_floor and rb_float_ceil return a zero receiver
# unscaled when ndigits > 0 (numeric.c:2475, :2008, :2217), preserving -0.0,
# and flo_truncate hands a negative receiver to flo_ceil (numeric.c:2601).
p(-0.0.truncate(1))
p((-0.0).truncate(300))
p((-0.0).round(400))
p((-0.0).ceil(2))
p((-0.0).floor(2))
p((-0.0).truncate(0))
p((-0.0).truncate(-1))
p(0.0.round(400))
p((-0.0001).truncate(2))
