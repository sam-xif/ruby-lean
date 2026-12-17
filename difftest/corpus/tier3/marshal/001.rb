# Strings: an empty and a one-byte ASCII-8BIT String, every byte value, a
# length past the one-byte `w_long` form, UTF-8 text of two, three and four
# bytes per character, and the object table: the same String twice is one entry
# and an `@` link, while two equal Strings are two entries.
bin = "".b
256.times { |i| bin << i.chr }
long = ("é" * 200)
s = "naïve"
cases = ["".b, 255.chr.b, bin, long, "日本語", "emoji 😀", s, [s, s, "naïve"]]
cases.each do |v|
  d = Marshal.dump(v)
  back = Marshal.load(d)
  p [d.bytes.length, d.bytes[0, 24], back == v]
end
pair = Marshal.load(Marshal.dump([s, s, "naïve"]))
p [pair[0].equal?(pair[1]), pair[0].equal?(pair[2]), pair[2] == s]
p Marshal.load(Marshal.dump(bin)).bytes == bin.bytes
p Marshal.load(Marshal.dump("日本語")).length
