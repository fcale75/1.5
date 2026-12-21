import ACSP.PELDualVectors

/-! # Scalar multiplication in the two coefficients -/
namespace ACSP.Picard.Sim.PEL
noncomputable section
open scoped TensorProduct DualNumber
open TrivSqZeroExt
variable {S V : Type} [CommRing S] [Algebra ℚ S] [AddCommGroup V] [Module ℚ V]
local notation "M" => S ⊗[ℚ] V
local notation "W" => (DualNumber S) ⊗[ℚ] V

theorem dualVector_zero (x : M) : dualVector x 0 = constantVector x := by
  rw [dualVector,map_zero,smul_zero,add_zero]

theorem dualVector_scalar_const (r : DualNumber S) (x : M) :
    r • constantVector x = dualVector (r.fst • x) (r.snd • x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add,dual_smul_add,hx,hy,dualVector_add,smul_add,smul_add]
  | tmul s v =>
    change r • ((inl s : DualNumber S) ⊗ₜ[ℚ] v) = _
    rw [TensorProduct.smul_tmul',TensorProduct.smul_tmul',TensorProduct.smul_tmul',
      smul_eq_mul,smul_eq_mul,smul_eq_mul,dualVector_tmul]
    have e : r * inl s = inl (r.fst * s) + inr (r.snd * s) := by
      apply TrivSqZeroExt.ext <;> simp
    rw [e]

theorem dualVector_scalar (r : DualNumber S) (x y : M) :
    r • dualVector x y = dualVector (r.fst • x) (r.snd • x + r.fst • y) := by
  have step : r • (ε : DualNumber S) • constantVector y = (r * ε) • constantVector y :=
    smul_smul r (ε : DualNumber S) (constantVector y)
  rw [dualVector,dual_smul_add,step,dualVector_scalar_const,dualVector_scalar_const,
    dualVector_add,TrivSqZeroExt.fst_mul,DualNumber.snd_mul,DualNumber.fst_eps,
    DualNumber.snd_eps,mul_zero,zero_smul,add_zero,mul_one,mul_zero,add_zero]

theorem dualVector_inl (s : S) (x y : M) :
    (inl s : DualNumber S) • dualVector x y = dualVector (s • x) (s • y) := by
  rw [dualVector_scalar,fst_inl,snd_inl,zero_smul,zero_add]

theorem dualVector_eps (x y : M) :
    (ε : DualNumber S) • dualVector x y = dualVector 0 x := by
  rw [dualVector_scalar,DualNumber.fst_eps,DualNumber.snd_eps,zero_smul,one_smul,
    zero_smul,add_zero]

theorem dualVector_surj (v : W) : ∃ x y : M, v = dualVector x y :=
  ⟨_,_,(dualVector_parts v).symm⟩

theorem dualVector_eq {x y u v : M} :
    dualVector x y = dualVector u v ↔ x = u ∧ y = v := by
  constructor
  · intro h
    exact ⟨by simpa only [dualVector_value] using congrArg vectorValue h,
      by simpa only [dualVector_derivative] using congrArg vectorDerivative h⟩
  rintro ⟨rfl,rfl⟩
  rfl

end
end ACSP.Picard.Sim.PEL

