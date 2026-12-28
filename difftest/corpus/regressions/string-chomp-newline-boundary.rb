# CRuby's chompped_length (string.c:10054) routes both chomp() and
# chomp("\n") through smart_chomp (string.c:10025), so both drop a trailing
# "\r\n", "\n" or bare "\r"; chomp("") drops every trailing "\n"/"\r\n" pair
# but keeps a bare "\r".
cases = [
  ["abc\r\n", nil, "abc"], ["abc\r", nil, "abc"], ["abc\n", nil, "abc"],
  ["abc\r\n", "\n", "abc"], ["abc\r", "\n", "abc"], ["abc\n\n", "\n", "abc\n"],
  ["abc\r\n", "\r", "abc\r\n"], ["abc\r", "\r", "abc"],
  ["abc\r", "", "abc\r"], ["abc\n\r", "", "abc\n\r"], ["abc\r\r\n", "", "abc\r"],
  ["abc\n\n", "", "abc"], ["abc\r\n\r\n", "", "abc"], ["abc\r\n", "\r\n", "abc"]
]
cases.each do |s, a, want|
  got = a.nil? ? s.chomp : s.chomp(a)
  p [s, a, got, got == want]
end
