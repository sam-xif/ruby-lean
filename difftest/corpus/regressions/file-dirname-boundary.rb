# CRuby's File.dirname is `rb_file_dirname_n` (file.c:5023): it strips a
# trailing run of separators and collapses separator runs before the last
# component, and takes an optional level. The model scanned backward from the
# final character, so "/a/b/" answered "/a/b" and "a//b" answered "a/", and it
# rejected the level argument completely.

paths = ["", "/", "//", "///", "/a", "/a/", "/a/b", "/a/b/", "a//b", "/a//b",
         "/a/b//", "/./", ".//", "a", ".", "./", "//a", "//a/b", "/a/b/c/"]
paths.each do |path|
  puts "#{path.inspect} => #{File.dirname(path).inspect}"
end

[-1, 0, 1, 2, 3, 4].each do |level|
  begin
    puts "level #{level}: #{File.dirname("/a/b/c/", level).inspect}"
  rescue StandardError => e
    puts "level #{level}: #{e.class}: #{e.message}"
  end
end
