# frozen_string_literal: true

# The core prelude: the files of this directory run in the order of their
# names, as one program. See ../README.md for the rules of writing them.

# ─── BasicObject ────────────────────────────────────────────────────────────

class BasicObject
  # `!=` *is* the negation of `==` in Ruby, so it must **dispatch** `==` — a
  # builtin comparing payloads gets `ma != "a_"` wrong the moment a subclass
  # overrides `==` (test_yjit_115). One definition here covers every class.
  def !=(other)
    !(self == other)
  end
end
