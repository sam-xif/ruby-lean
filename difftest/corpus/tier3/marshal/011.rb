# Pseudo-random values built from what Marshal handles without user code,
# dumped and loaded: the bytes are compared with CRuby's, the loaded value must
# equal the original, and dumping it again must give the same bytes.
class Pt
  attr_accessor :x, :y
end

# A small linear congruential generator, so the program depends on nothing
# but integer arithmetic.
$seed = 7

def rnd(n)
  $seed = ($seed * 1_103_515_245 + 12_345) % 2_147_483_648
  $seed % n
end

def gen(depth)
  k = depth > 3 ? rnd(6) : rnd(10)
  case k
  when 0 then nil
  when 1 then rnd(2) == 0
  when 2 then (rnd(100_000) - 50_000) * 2**rnd(70)
  when 3 then (rnd(2000) - 1000) / 8.0
  when 4 then ("k" + rnd(12).to_s).to_sym
  when 5 then "é" * (rnd(3) + 1) + rnd(1000).to_s
  when 6 then Array.new(rnd(5)) { gen(depth + 1) }
  when 7
    h = {}
    rnd(4).times { h[("h" + rnd(9).to_s).to_sym] = gen(depth + 1) }
    h
  when 8
    pt = Pt.new
    pt.x = gen(depth + 1)
    pt.y = gen(depth + 1)
    pt
  else (rnd(10)..rnd(10) + 10)
  end
end

def same?(a, b)
  return a.class == b.class && same?(a.x, b.x) && same?(a.y, b.y) if a.is_a?(Pt)
  return a.length == b.length && a.each_index.all? { |i| same?(a[i], b[i]) } if a.is_a?(Array)
  return a.keys == b.keys && a.keys.all? { |k| same?(a[k], b[k]) } if a.is_a?(Hash)
  return b.is_a?(Range) && a.begin == b.begin && a.end == b.end && a.exclude_end? == b.exclude_end? if a.is_a?(Range)
  a == b
end

sums = []
60.times do
  v = gen(0)
  d = Marshal.dump(v)
  back = Marshal.load(d)
  sums.push([d.bytes.length, d.bytes.sum, same?(back, v), Marshal.dump(back) == d])
end
sums.each { |s| p s }
