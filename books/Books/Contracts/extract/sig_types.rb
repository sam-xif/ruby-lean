# frozen_string_literal: true

# Sorbet types in contracts, read by the type-soundness book's reader.
#
# `to_ty` in Books/TypeSoundness/scripts/read_sigs.rb reads a type's source text
# into the type checker's grammar (Checker/Lang/Ty.lean), the `Ty` that `denM`
# is defined over. The extractor reads every `sig` type with it, and renders the
# result two ways: as a Ruby test of a value (for the postcondition program and
# the sample runs) and as a Lean term (for a statement made with `denM`).
#
# Two things `to_ty` does not read, handled here:
#
#   * A qualified class name (`Geo::Point`, `::Point`). Each is replaced by a
#     plain stand-in name before `to_ty` reads the text, and put back after.
#   * Which class a name means. `to_ty` keeps the name as written; it is
#     resolved here the way Ruby would, innermost scope first, among the
#     program's classes, and otherwise must be a builtin class.
require_relative "../../TypeSoundness/scripts/read_sigs"

module ContractExtract
  module SigTypes
    # Builtin classes a type may name; a program class is found by resolution.
    BUILTIN_CLASSES = %w[
      String Array Hash Object BasicObject Numeric Comparable Enumerable Kernel Proc Range Regexp
      Exception StandardError Struct
    ].freeze

    # A constant path: `A`, `A::B`, `::A`.
    CONSTANT_PATH = /(?<![\w:])(?:::)?[A-Z]\w*(?:::[A-Z]\w*)*/

    STAND_IN = "ContractQualifiedName"

    WHAT_IS_READ = "a type may be Integer, String, Float, Symbol, T::Boolean, NilClass, a class, " \
                   "T.nilable(…), T.any of two types, T::Array[…] or T::Hash[…, …]"

    module_function

    # `text` as a type, with every class name resolved by `resolve` (a name and
    # its full path, or nil); raises Unsupported with `where` if it cannot be read.
    def read(text, where, &)
      return { "tag" => "any" } if text == "void"

      names = {}
      flat = text.gsub(CONSTANT_PATH) do |path|
        next path unless path.include?("::") && !path.start_with?("T::")

        stand_in = "#{STAND_IN}#{names.length}"
        names[stand_in] = path.delete_prefix("::")
        stand_in
      end
      ty = to_ty(flat)
      raise Unsupported, "#{where}: cannot read the type #{text}; #{WHAT_IS_READ}" unless ty

      resolved(ty, names, text, where, &)
    end

    def resolved(ty, names, text, where, &resolve)
      case ty["tag"]
      when "cls", "clsOf"
        name = names.fetch(ty["name"], ty["name"])
        full = resolve.call(name) || (BUILTIN_CLASSES.include?(name) ? name : nil)
        unless full
          inside = name == text ? "" : " in #{text}"
          raise Unsupported, "#{where}: #{name}#{inside} is not a class the program defines"
        end

        ty.merge("name" => full)
      else
        ty.to_h { |k, v| [k, v.is_a?(Hash) ? resolved(v, names, text, where, &resolve) : v] }
      end
    end

    # Does an Array type occur in `ty`?
    def array?(ty)
      ty["tag"] == "arrayOf" || ty.values.any? { |v| v.is_a?(Hash) && array?(v) }
    end

    # A Ruby expression testing that `value` (a variable) has type `ty`; nil when
    # every value does (`void`, `T.untyped`).
    def ruby_check(ty, value, depth = 0)
      return nil if ty["tag"] == "any"

      check(ty, value, depth)
    end

    def check(ty, value, depth)
      case ty["tag"]
      when "int" then "#{value}.is_a?(Integer)"
      when "float" then "#{value}.is_a?(Float)"
      when "sym" then "#{value}.is_a?(Symbol)"
      when "bool" then "(#{value} == true || #{value} == false)"
      when "nilT" then "#{value}.nil?"
      when "any" then "true"
      when "never" then "false"
      when "cls" then "#{value}.is_a?(#{ty["name"]})"
      when "clsOf" then "#{value}.equal?(#{ty["name"]})"
      when "nilable" then "(#{value}.nil? || #{check(ty["elem"], value, depth)})"
      when "union" then "(#{check(ty["l"], value, depth)} || #{check(ty["r"], value, depth)})"
      when "arrayOf"
        e = "contract_e#{depth}__"
        "(#{value}.is_a?(Array) && #{value}.all? { |#{e}| #{check(ty["elem"], e, depth + 1)} })"
      when "hashOf"
        k = "contract_k#{depth}__"
        v = "contract_v#{depth}__"
        "(#{value}.is_a?(Hash) && #{value}.all? { |#{k}, #{v}| " \
          "#{check(ty["key"], k, depth + 1)} && #{check(ty["val"], v, depth + 1)} })"
      else raise Unsupported, "a type of kind #{ty["tag"]} cannot be checked"
      end
    end

    # `ty` as a Lean term of type `Checker.Ty`.
    def lean(ty)
      case ty["tag"]
      when "int", "bool", "nilT", "sym", "float", "any", "never" then ".#{ty["tag"]}"
      when "cls" then "(.cls #{ty["name"].inspect})"
      when "clsOf" then "(.clsOf #{ty["name"].inspect})"
      when "nilable" then "(.nilable #{lean(ty["elem"])})"
      when "union" then "(.union #{lean(ty["l"])} #{lean(ty["r"])})"
      when "arrayOf" then "(.arrayOf #{lean(ty["elem"])})"
      when "hashOf" then "(.hashOf #{lean(ty["key"])} #{lean(ty["val"])})"
      else raise Unsupported, "a type of kind #{ty["tag"]} has no Lean form here"
      end
    end
  end
end
