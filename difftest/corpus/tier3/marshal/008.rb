# Ranges, which CRuby writes as `o` records of class Range with the instance
# variables `excl`, `begin` and `end`, and reads back through Range's compat
# loader: Integer, Float and String bounds, exclusive ends, endless and
# beginless Ranges, and one Range shared between two places.
rs = [(1..3), (1...3), (0.5..2.5), ("a".b.."zz".b), (5..), (..5), (nil..nil), (-(2**40)..2**40)]
rs.each do |r|
  d = Marshal.dump(r)
  back = Marshal.load(d)
  p [d.bytes, back, back.begin == r.begin, back.end == r.end, back.exclude_end? == r.exclude_end?]
end
r = (1..10)
pair = Marshal.load(Marshal.dump([r, r]))
p [pair[0].equal?(pair[1]), pair[0].sum]
