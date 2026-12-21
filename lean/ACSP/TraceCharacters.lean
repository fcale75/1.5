import ACSP.TraceIdele

/-!
# One rational character for each odd prime

All places over p use the same rational character. At v the multiplier
is 2^c times the v-component of the single idele of inverse differents.
-/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian NumberField IsDedekindDomain Sp Sp.Parameter
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
noncomputable section

variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]

def rationalCharacter (p : ℕ) [Fact p.Prime] (nonzero : (p:k) ≠ 0) : ℚ_[p] → kˣ :=
  (Picard.padic_conductor (t := p) nonzero).choose

omit [CharP k 2] in
theorem rationalCharacter_kernel (p : ℕ) [Fact p.Prime] (nonzero : (p:k) ≠ 0) (x : ℚ_[p]) :
    rationalCharacter p nonzero x = 1 ↔ x ∈ PadicInt.subring p :=
  rational_kernel (Picard.padic_conductor (t := p) nonzero).choose_spec.choose_spec x

namespace OddPlace
variable {F : Type} [Field F] [NumberField F] (v : OddPlace F)
attribute [local instance] prime_fact padicAlgebra scalar_continuous finite
local notation "K" => FieldAt v

def character (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] (c : ℕ) :
    Multiplicative K →* kˣ :=
  scaled (traceCharacter v.localTrace
    (Picard.padic_conductor (t := v.p) (v.nonzero k)).choose_spec.choose_spec)
    (2^c * (idele F v.val).val)

theorem character_apply (c : ℕ) (x : K) :
    character v k c (.ofAdd x) =
      rationalCharacter v.p (v.nonzero k)
        (v.localTrace (2^c * (idele F v.val).val * x)) := rfl

theorem character_dual (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] (c : ℕ) :
    SelfDual (ringAt v) (character v k c) := by
  have mem : (2 : K) ∈ ringAt v := by
    rw [show (2 : K) = 1+1 by ring]
    exact (ringAt v).add_mem (ringAt v).one_mem (ringAt v).one_mem
  have eq (x y : K) :
      character v k c (.ofAdd (x*y)) = 1 ↔
        v.localTrace ((idele F v.val).val * ((2^c * x) * y)) ∈ PadicInt.subring v.p := by
    rw [character_apply, rationalCharacter_kernel, mul_comm (2^c : K)]
    simp only [mul_assoc]
  constructor
  · intro x hx
    have h := (v.idele_dual _).mpr ((ringAt v).mul_mem ((ringAt v).pow_mem mem c) hx)
    simpa only [mul_one] using (eq x 1).mpr (h 1 (ringAt v).one_mem)
  · intro x test
    have h := (v.idele_dual (2^c * x)).mp (fun y hy => (eq x y).mp (test y hy))
    have inv : (2 : K)⁻¹ ∈ ringAt v := half v.val v.property
    have m := (ringAt v).mul_mem ((ringAt v).pow_mem inv c) h
    rwa [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero c (by norm_num : (2:K) ≠ 0))] at m

end OddPlace
end
end ACSP.Arithmetic.HamiltonSplit
