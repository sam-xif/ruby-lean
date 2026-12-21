# CRuby's File.basename, File.dirname and File.extname convert their path
# through FilePathStringValue, i.e. rb_get_path (file.c:262): to_path then
# to_str, never to_s, and a NUL byte is rejected. The prelude called to_s, so
# an Integer was stringified, a to_s-only object was accepted, and a to_path or
# to_str object was rendered as #<...>.

def show
  yield.inspect
rescue StandardError => e
  "#{e.class}: #{e.message}"
end

class PathLike
  def to_path = "/p.rb"
end
class StrLike
  def to_str = "s.rb"
end
class ToSOnly
  def to_s = "s.rb"
end

[123, nil, ToSOnly.new, StrLike.new, PathLike.new].each do |x|
  b = show { File.basename(x) }
  d = show { File.dirname(x) }
  e = show { File.extname(x) }
  puts "#{x.class}: #{b} #{d} #{e}"
end
puts show { File.basename("a\0b") }
