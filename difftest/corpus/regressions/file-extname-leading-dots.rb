# CRuby's File.extname uses ruby_enc_find_extname (file.c:5112), which skips
# the leading run of dots in the last component before looking for the last
# dot. A dotfile has no extension, and a name whose only dots are leading
# ("..", "...", "..a") answers "". The model scanned back to index 1, so it
# answered "." for ".." and "...", and ".a" for "..a".

["", ".", "..", "...", "..a", "../..", "/..", ".a", ".profile", ".a.b",
 "a.b", "a..b", "a.b.c", "foo.", "dir/..a", "dir/a.b/", "/..a.b"].each do |p|
  puts "#{p.inspect} => #{File.extname(p).inspect}"
end
