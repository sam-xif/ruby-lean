# frozen_string_literal: true

# ─── Hash keys whose `hash` is written in Ruby ─────────────────────────────
#
# A key that is a plain object whose `hash` is written in Ruby and whose `eql?`
# is Object's (`Builtins.rubyHashKey`) is matched by identity, which agrees with
# CRuby as long as its `hash` answers one Integer (`__key_hash_record` checks).
# The builtins defer such a key to these twins, which call `hash` as often as
# CRuby's table does and then run the builtin under its `_hashed` name:
#
# * `[]`, `key?` (and its aliases) and `fetch`: once, or not at all on an empty
#   Hash;
# * `delete` and `[]=`: once, and not at all on a frozen Hash, which raises
#   first;
# * a literal: once per key, after every key and value has been evaluated.
#
# Declined: adding a new key to a Hash of eight entries, which may grow a small
# table and call `hash` on every stored key again; a block passed to `fetch` or
# `delete`; and a call from the prelude's own methods, whose CRuby counterparts
# are C functions that hash in their own pattern.
class Hash
  def __key_hash(key)
    __key_hash_record(key, key.__send__(:hash))
  end

  def __hash_from_library
    __unsupported__("a library method hashing a key whose hash is written in Ruby")
  end

  def __hash_aref(key)
    return __hash_from_library if __called_from_library?
    __key_hash(key) unless empty?
    __aref_hashed(key)
  end

  def __hash_key_p(key)
    return __hash_from_library if __called_from_library?
    __key_hash(key) unless empty?
    __key_p_hashed(key)
  end

  def __hash_fetch(key, *rest)
    return __hash_from_library if __called_from_library?
    return __unsupported__("Hash#fetch with a block and a key whose hash is written in Ruby") if block_given?
    __key_hash(key) unless empty?
    __fetch_hashed(key, *rest)
  end

  def __hash_delete(key)
    return __hash_from_library if __called_from_library?
    return __unsupported__("Hash#delete with a block and a key whose hash is written in Ruby") if block_given?
    __key_hash(key) unless frozen?
    __delete_hashed(key)
  end

  def __hash_aset(key, value)
    return __hash_from_library if __called_from_library?
    __hash_store(key, value)
  end

  # `rb_hash_aset`, which `Marshal.load` also calls.
  def __hash_store(key, value)
    return __aset_hashed(key, value) if frozen?
    if size == 8 && !__key_p_hashed(key)
      return __unsupported__("adding a ninth key whose hash is written in Ruby to a Hash")
    end
    __key_hash(key)
    __aset_hashed(key, value)
  end

  def __hash_literal(keys)
    return __hash_from_library if __called_from_library?
    keys.each { |k| __key_hash(k) }
    self
  end
end
