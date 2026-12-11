# frozen_string_literal: true

# ruby-lean: contracts-runtime
#
# Pre- and postconditions on methods, checked at run time under CRuby:
#
#   require "sorbet-runtime"
#   require_relative "contracts"
#
#   class Power
#     extend T::Sig
#     extend Contracts
#
#     sig { params(b: Integer, n: Integer).returns(Integer) }
#     pre  { |b, n| n >= 0 }
#     post { |b, n, result| result == b**n }
#     def self.power(b, n)
#       result = 1
#       n.times do
#         invariant { result.is_a?(Integer) }
#         result *= b
#       end
#       result
#     end
#   end
#
# A method may also say which objects that existed before the call it may
# change, as an Array:
#
#   modifies { |x| [Tally::LOG] }
#
# The block takes the method's parameters, and `self` in it is the receiver.
# Constants in it are read at the top level, so write them in full. Without a
# `modifies`, a method may change no object that existed before the call; it may
# change the objects it allocates. `modifies` is not checked at run time: only a
# proof checks it.
#
# `pre`, `post` and `modifies` attach to the next method the class or module defines, and
# that method then raises `Contracts::PreconditionFailed` when called with
# arguments the precondition rejects, and `Contracts::PostconditionFailed` when
# its result fails the postcondition. `invariant { … }` raises
# `Contracts::InvariantFailed` when its block is false or nil, and returns nil.
#
# `bin/prove-contracts` reads the same annotations and tries to prove them for
# every input. It recognizes this file by the `ruby-lean: contracts-runtime`
# line above and does not include it in the programs it proves things about.
module Contracts
  class Violation < StandardError; end
  class PreconditionFailed < Violation; end
  class PostconditionFailed < Violation; end
  class InvariantFailed < Violation; end

  # `invariant`, available inside the methods of a class that extends Contracts.
  module Checks
    private

    def invariant
      raise InvariantFailed, "invariant failed" unless yield

      nil
    end
  end

  def self.extended(base)
    super
    base.include(Checks)
    base.extend(Checks)
  end

  # A module whose `name` checks the contract around the method it overrides.
  def self.wrapper(name, pre, post)
    Module.new do
      define_method(name) do |*args, &blk|
        raise PreconditionFailed, "precondition of #{name} failed for #{args.inspect}" if pre && !pre.call(*args)

        result = super(*args, &blk)
        if post && !post.call(*args, result)
          raise PostconditionFailed, "postcondition of #{name} failed for #{args.inspect} => #{result.inspect}"
        end

        result
      end
    end
  end

  def pre(&block)
    contract_pending[:pre] = block
    nil
  end

  def post(&block)
    contract_pending[:post] = block
    nil
  end

  def modifies(&block)
    contract_pending[:modifies] = block
    nil
  end

  def method_added(name)
    super
    contract_attach(self, name)
  end

  def singleton_method_added(name)
    super
    contract_attach(singleton_class, name)
  end

  private

  def contract_pending
    @contract_pending ||= {}
  end

  def contract_attach(target, name)
    pending = @contract_pending
    return if pending.nil? || (pending.keys - [:modifies]).empty?

    @contract_pending = nil
    target.prepend(Contracts.wrapper(name, pending[:pre], pending[:post]))
  end
end
