# `Range#count` forwards a block or argument to `Enumerable#count`; CRuby's
# `range_count` (range.c:2454) only uses its size fast path when neither is
# given and the range has an Integer beginning.
def show(label)
  puts "#{label} => #{yield.inspect}"
rescue StandardError => e
  puts "#{label} => #{e.class}: #{e.message}"
end

show("block") { (1..5).count { |x| x.even? } }
show("argument") { (1..5).count(3) }
show("missing") { (1..5).count(9) }
show("no argument") { (1..5).count }
show("exclude end") { (1...5).count }
show("empty") { (5..1).count }
show("wrong arity") { (1..5).count(1, 2) }
show("array") { [1, 2, 1].count(1) }
