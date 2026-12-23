import ACSP.DepthQuotient
import ACSP.CompletedIdealOrder
import ACSP.HamiltonPlace

/-! # The support and period exponents at a finite place

Use the additive order of the parameter, with no restriction on its sign.
-/
namespace ACSP.Sp.Parameter.Depth
open NumberField IsDedekindDomain HeightOneSpectrum IsLocalRing
open Filter Topology Module
noncomputable section
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "R" => v.adicCompletionIntegers F

def width (j : ℕ) (d : ℤ) := if (j:ℤ) % 2 = d % 2 then j else j - 1

theorem twice_floor {j : ℕ} (pos : 0 < j) (d : ℤ) :
    2 * (((j:ℤ)+d)/2) - d = width j d := by
  unfold width
  split <;> omega

variable {c s : (v.adicCompletion F)ˣ}
    {j : ℕ} {d : ℤ} {π : (v.adicCompletion F)ˣ}
    (p : Valued.v π.val = WithZero.exp (-1 : ℤ))
    (a : Valued.v c.val = WithZero.exp (-d))
    (b : Valued.v s.val = WithZero.exp (((j:ℤ)+d)/2))

include p in
theorem scaling (j : ℕ) (d : ℤ) :
    Valued.v (π ^ (-(((j:ℤ)+d)/2))).val = WithZero.exp (((j:ℤ)+d)/2) := by
  rw [Units.val_zpow_eq_zpow_val,map_zpow₀,p,← WithZero.exp_zsmul,zsmul_eq_mul,mul_neg_one,Int.cast_id,neg_neg]

include a b

theorem width_value (pos : 0 < j) :
    Valued.v (c.val*s.val^2) = WithZero.exp (width j d : ℤ) := by
  rw [map_mul,map_pow,a,b,pow_two,← WithZero.exp_add,← WithZero.exp_add,← twice_floor pos]
  congr 1
  ring

include p in
theorem local_bounds (pos : 0 < j) : Bounds (R).toSubring c s (π.val^j) := by
  constructor
  · intro x
    change Valued.v (c.val*π.val^j*x^2) ≤ 1 ↔ Valued.v (x/s.val) ≤ 1
    rw [map_mul,map_mul,map_pow,map_pow,map_div₀,a,b,p,← WithZero.exp_nsmul,nsmul_eq_mul,
      mul_neg_one]
    by_cases hx : Valued.v x = 0
    · simp [hx]
    rw [← WithZero.exp_log hx,pow_two,← WithZero.exp_add,← WithZero.exp_add,
      ← WithZero.exp_add,← WithZero.exp_sub,← WithZero.exp_zero (M := ℤ),
      WithZero.exp_le_exp,WithZero.exp_le_exp]
    omega
  change Valued.v (c.val*s.val^2)⁻¹ ≤ 1
  rw [map_inv₀,width_value v a b pos,← WithZero.exp_neg,← WithZero.exp_zero (M := ℤ),
    WithZero.exp_le_exp]
  omega

theorem period_ideal (pos : 0 < j) (z : R) :
    c.val*s.val^2*z.val ∈ (R).toSubring ↔ z ∈ maximalIdeal (R) ^ width j d := by
  change Valued.v (c.val*s.val^2*z.val) ≤ 1 ↔ _
  rw [LocalHamilton.power,map_mul,width_value v a b pos,mul_comm,
    ← le_div_iff₀ (zero_lt_iff.mpr WithZero.exp_ne_zero),one_div,← WithZero.exp_neg]

end
end ACSP.Sp.Parameter.Depth
