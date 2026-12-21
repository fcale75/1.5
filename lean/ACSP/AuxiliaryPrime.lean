import ACSP.QuadraticProduct
import ACSP.SplitParameters

/-!
# The split prime used for the unitary surface

Choose t after fixing the coefficient characteristic and the
quadratic field, avoiding any given finite set of small primes.
The associated additive character is constructed over the actual
algebraic closure of the prime field.
-/
namespace ACSP.OddDivision
open Auxiliary

variable (K : Type*) [Field K] [NumberField K]

theorem auxiliary (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    ∃ (t : ℕ) (_ : Fact t.Prime), n < t ∧ 3 < t ∧ ℓ ≠ t ∧
      SplitAt K t ∧ Nonempty (Parameters (AlgebraicClosure (ZMod ℓ)) t) := by
  obtain ⟨t,hp,gt,s⟩ := split_prime K (max (max n 3) ℓ)
  have ne : ℓ ≠ t := by omega
  exact ⟨t,hp,by omega,by omega,ne,s,parameters ne⟩

end ACSP.OddDivision
