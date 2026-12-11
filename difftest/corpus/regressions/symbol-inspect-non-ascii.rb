# Symbol#inspect leaves a non-ASCII Symbol bare when every character is an
# identifier character and the whole Symbol is printable; a non-ASCII
# character counts as an identifier character. Hash#inspect's `key: value`
# shorthand follows the same rule.

# bare
p :é
p :"éa?"
p :"日本"
p :"aé="
p :"@é"
p :"@@é"
p :"$é"
p :"É"
p :"é!"
p :"é1"
p :"é="
p :" "
p :"​"
p :"́"
p :"\u{1f600}"
p :"a\u{1f600}"

# quoted
p :"é b"
p :"1é"
p :"é?="
p :" "

p({ é: 1, "日本": 2, "a b": 3, "\u{1f600}": 4, " ": 5, " ": 6 })
