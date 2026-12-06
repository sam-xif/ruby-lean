# frozen_string_literal: true

# Module's constructor allocates internally; its public allocate name is undefined.
class << Module
  undef_method :allocate
end
