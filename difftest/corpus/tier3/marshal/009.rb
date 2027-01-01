# Loading bytes written by hand, as CRuby would have written them: one-byte
# and multi-byte longs, a `;` link back to an earlier Symbol, an `@` link to an
# earlier Array, and a Symbol with its encoding (`I` `:` ... `E` true).
def bytes(*bs)
  s = "".b
  bs.each { |b| s << b.chr }
  s
end

def load(*bs)
  p Marshal.load(bytes(*bs))
end

load(4, 8, 105, 0)
load(4, 8, 105, 127)
load(4, 8, 105, 1, 200)
load(4, 8, 105, 2, 1, 1)
load(4, 8, 105, 255, 0)
load(4, 8, 105, 254, 255, 255)
load(4, 8, 91, 8, 58, 6, 97, 59, 0, 59, 0)
load(4, 8, 91, 7, 91, 6, 105, 6, 64, 6)
p Marshal.load(bytes(4, 8, 73, 58, 7, 195, 169, 6, 58, 6, 69, 84)) == :"é"
load(4, 8, 108, 43, 8, 0, 0, 0, 0, 0, 0, 0, 64)
load(4, 8, 108, 45, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
load(4, 8, 102, 8, 49, 101, 53)
load(4, 8, 102, 9, 45, 48, 46, 53)
