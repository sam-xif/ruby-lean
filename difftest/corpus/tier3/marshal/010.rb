# Every prefix of a valid stream is too short: `Marshal.load` raises
# ArgumentError "marshal data too short" wherever the stream is cut, inside a
# long, a String's bytes, a Symbol, a nested Array or Hash, a plain object or a
# Range. The whole stream loads.
class Box
  def initialize(v)
    @v = v
  end
end

d = Marshal.dump([1, 300, -70_000, "élan", :sym, :sym, { k: [2**40] }, Box.new(0.5), (1..2)])
(2...d.bytes.length).each do |i|
  begin
    Marshal.load(d[0, i])
    p [i, :loaded]
  rescue ArgumentError => e
    p [i, e.message] if i % 7 == 0 || i > d.bytes.length - 4
  end
end
p Marshal.load(d).length
