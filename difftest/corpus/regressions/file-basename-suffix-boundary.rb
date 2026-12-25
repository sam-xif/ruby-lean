# CRuby's File.basename (file.c:4942) converts an explicit suffix first with
# StringValue (to_str only), rejects a NUL byte in it when the path has a last
# component (file.c:4971), and rmext (file.c:4826) skips the leading run of
# dots for ".*". The prelude treated explicit nil as absent, ignored the
# suffix's to_str and NUL bytes, converted the path first, and kept a leading
# dot in names like ".." when removing ".*".

def show
  yield.inspect
rescue StandardError => e
  "#{e.class}: #{e.message}"
end

cases = [["..", ".*"], ["...", ".*"], ["..a", ".*"], ["a.rb", nil],
         ["", nil], ["a.rb", "a\0b"], ["", "a\0b"], ["/", "a\0b"],
         ["/a/", "a\0b"], [123, nil], [123, :x]]
cases.each { |p, s| puts show { File.basename(p, s) } }

class StrLike
  def to_str = ".rb"
end

class BadStr
  def to_str = nil
end

puts show { File.basename("a.rb", StrLike.new) }
puts show { File.basename("a.rb", BadStr.new) }
