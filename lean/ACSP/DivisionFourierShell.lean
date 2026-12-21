import ACSP.RamifiedPrime
import ACSP.DivisionDepth

/-! # The reduced trace on the first two Fourier shells

The valuation on the quaternion algebra is the valuation of the reduced norm.
The reduced trace is integral for elements of valuation at least minus one. -/
namespace ACSP.OddDivision
open NumberField IsDedekindDomain HeightOneSpectrum Hermitian Hermitian.QuaternionModel
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra (v.adicCompletion F) A]
    (C : QuaternionModel (v.adicCompletion F) A) {k : Type} [Field k]
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F

def reducedTrace (x : A) : Kᵥ :=
  (C.fixed (x := x + star x) (by simp [add_comm])).choose

theorem reducedTrace_scalar (x : A) :
    algebraMap Kᵥ A (reducedTrace C x) = x + star x :=
  (C.fixed (x := x + star x) (by simp [add_comm])).choose_spec

theorem reducedTrace_sub (x y : A) :
    reducedTrace C (x-y) = reducedTrace C x - reducedTrace C y := by
  apply (algebraMap Kᵥ A).injective
  rw [map_sub,reducedTrace_scalar,reducedTrace_scalar,reducedTrace_scalar,star_sub]
  abel

theorem reducedTrace_integral (x : A)
    (small : Valued.v (C.nrd x) < WithZero.exp (2 : ℤ)) :
    reducedTrace C x ∈ Oᵥ := by
  have h := C.trace_le x (reducedTrace_scalar C x)
  rw [← norm_pow,Valued.toNormedField.norm_le_iff,map_pow] at h
  have lt := h.trans_lt small
  change Valued.v (reducedTrace C x) ≤ 1
  by_cases z : Valued.v (reducedTrace C x) = 0
  · rw [z]; exact zero_le_one
  rw [← WithZero.exp_log z,← WithZero.exp_nsmul,nsmul_eq_mul,WithZero.exp_lt_exp] at lt
  rw [← WithZero.exp_log z,← WithZero.exp_zero (M := ℤ),WithZero.exp_le_exp]
  omega

def shell (j : ℕ) := {x : A | Valued.v (C.nrd x) = WithZero.exp (j : ℤ)}

def phase (ψ : Kᵥ →+ Additive kˣ) (u x : A) : k :=
  (ψ (reducedTrace C (u*x))).toMul.val

theorem phase_eq {s j : ℕ} (hj : j ≤ 2+s) {u : A}
    (small : Valued.v (C.nrd (u-1)) < WithZero.exp (-(s : ℤ)))
    (ψ : Kᵥ →+ Additive kˣ) (triv : ∀ t ∈ Oᵥ, ψ t = 0)
    (x : shell C j) : phase C ψ u x.val = phase C ψ 1 x.val := by
  have lt : Valued.v (C.nrd ((u-1)*x.val)) < WithZero.exp (2:ℤ) := by
    rw [C.nrd_mul,map_mul,x.property]
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right small WithZero.exp_pos)
    rw [← WithZero.exp_add,WithZero.exp_le_exp]
    omega
  have e := triv _ (reducedTrace_integral C _ lt)
  rw [sub_mul,reducedTrace_sub,map_sub,sub_eq_zero] at e
  unfold phase
  rw [e]

end
end ACSP.OddDivision
