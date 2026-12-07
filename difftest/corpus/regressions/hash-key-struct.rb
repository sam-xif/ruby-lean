# Struct defines eql? and hash over its members. The model's Hash and
# Array#uniq matched Struct instances by identity, so equal members were two keys.
S = Struct.new(:a)
h = { S.new(1) => 2 }
p h[S.new(1)]
p [S.new(1), S.new(1)].uniq.size
