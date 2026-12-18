# Rounding past double precision must leave the receiver unchanged.
p 1.0.round(310)
p 1.0.ceil(310)
p 1.0.floor(310)
p 1.0.truncate(310)
p(-1.0.round(310))
p 0.0.round(310)
p 12345.6789.round(30)
