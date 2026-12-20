# CRuby's File.join is `rb_file_join` (file.c:5266): it splices arrays
# recursively, converts every leaf through `to_path`/`to_str` (never `to_s`),
# strips the result's trailing separators only before a component that starts
# with one, and inserts a separator only when the result has none.

["a/", "a//", "/", ""].each do |a|
  ["b", "/b", "", "b/"].each do |b|
    puts "#{a.inspect}, #{b.inspect} => #{File.join(a, b).inspect}"
  end
end
puts File.join("a", ["b", ["c"]], "d").inspect
puts File.join("a", [], "b").inspect
puts File.join([], "b").inspect

class PathLike
  def to_path = "/p"
end
class StrLike
  def to_str = "s"
end
class ToSOnly
  def to_s = "s"
end
[PathLike.new, StrLike.new, ToSOnly.new, 1, nil].each do |x|
  begin
    puts File.join("a", x).inspect
  rescue StandardError => e
    puts "#{e.class}: #{e.message}"
  end
end
puts File.join("a\0b") rescue puts "#{$!.class}: #{$!.message}"
begin
  a = []
  a << a
  puts File.join(a).inspect
rescue StandardError => e
  puts "#{e.class}: #{e.message}"
end
s = "a"
j = File.join(s)
j << "b"
puts s.inspect
puts j.inspect
