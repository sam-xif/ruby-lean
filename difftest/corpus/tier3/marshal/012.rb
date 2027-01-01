# What `Marshal.dump` returns and what the module says about itself: an
# ASCII-8BIT String starting with the version bytes, a fresh String on every
# call, and the version constants.
d = Marshal.dump([1, "é"])
p [d.encoding, d.bytes[0, 2], d.frozen?]
p Marshal.dump(nil).equal?(Marshal.dump(nil))
p [Marshal::MAJOR_VERSION, Marshal::MINOR_VERSION]
p Marshal.load(Marshal.dump(Marshal.dump(:x))) == Marshal.dump(:x)
