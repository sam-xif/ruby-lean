# What `Marshal.load` raises on a stream it cannot read: a newer minor version
# is TypeError naming both versions; a stream that ends early, at any point, is
# ArgumentError "marshal data too short"; a class that is not defined is
# ArgumentError "undefined class/module <name>". Bytes after a complete value
# are ignored.

def try
  p yield
rescue => e
  p [e.class, e.message]
end

try { Marshal.load(4.chr + 9.chr + "T") }
try { Marshal.load(4.chr + 8.chr) }
try { Marshal.load(4.chr + 8.chr + "[" + 7.chr + "i" + 6.chr) }
try { Marshal.load(4.chr + 8.chr + "o:" + 8.chr + "Zzz" + 0.chr) }
try { Marshal.load(4.chr + 8.chr + "\"" + 10.chr + "ab") }
try { Marshal.load(4.chr + 8.chr + "i" + 6.chr + "trailing") }
try { Marshal.load(Marshal.dump([:a, :b, :a, :b])) }
try { Marshal.load(Marshal.dump({ k: [1.5, 1.5, 2**40, 2**40] })) }
