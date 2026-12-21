import ACSP.PELDualAutomorphism

/-! # The first-order equation for the multiplier -/
namespace ACSP.Picard.Sim.PEL
noncomputable section
open scoped TensorProduct DualNumber
open TrivSqZeroExt
variable {S V : Type} [CommRing S] [Algebra ℚ S] [AddCommGroup V] [Module ℚ V]
local notation "M" => S ⊗[ℚ] V
local notation "W" => (DualNumber S) ⊗[ℚ] V
variable (q : LinearMap.BilinForm ℚ V)
local notation "q₀" => LinearMap.BilinForm.baseChange S q
local notation "q₁" => LinearMap.BilinForm.baseChange (DualNumber S) q

theorem constantVector_pair (x y : M) :
    q₁ (constantVector x) (constantVector y) = inl (q₀ x y) := by
  induction x using TensorProduct.inductionOn with
  | add x z hx hz =>
    rw [map_add,map_add,LinearMap.add_apply,hx,hz,map_add,LinearMap.add_apply,inl_add]
  | tmul s x =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => rw [map_add,map_add,hy,hz,map_add,inl_add]
    | tmul t y =>
      change q₁ ((inl s : DualNumber S) ⊗ₜ[ℚ] x) ((inl t : DualNumber S) ⊗ₜ[ℚ] y) = _
      rw [LinearMap.BilinForm.baseChange_tmul,LinearMap.BilinForm.baseChange_tmul,
        ← inl_mul,inl_smul]

theorem dualVector_pair (x y u v : M) :
    q₁ (dualVector x y) (dualVector u v) =
      inl (q₀ x u) + inr (q₀ y u + q₀ x v) := by
  rw [dualVector,dualVector]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    constantVector_pair,smul_eq_mul]
  apply TrivSqZeroExt.ext <;> simp [add_comm]

def firstOrderUnit (c : S) : (DualNumber S)ˣ where
  val := 1 + inr c
  inv := 1 + inr (-c)
  val_inv := by apply TrivSqZeroExt.ext <;> simp
  inv_val := by apply TrivSqZeroExt.ext <;> simp

theorem firstOrder_similitude (X : Module.End S (M)) (c : S) :
    (∀ x y, q₁ (firstOrderAut X x) (firstOrderAut X y) = (firstOrderUnit c).val * q₁ x y) ↔
      ∀ x y, q₀ (X x) y + q₀ x (X y) = c * q₀ x y := by
  constructor
  · intro h x y
    have e := h (dualVector x 0) (dualVector y 0)
    rw [firstOrderAut_apply,firstOrderAut_apply,dualVector_pair,dualVector_pair] at e
    simpa [firstOrderUnit] using congrArg TrivSqZeroExt.snd e
  intro h a b
  obtain ⟨x,y,rfl⟩ := dualVector_surj a
  obtain ⟨u,v,rfl⟩ := dualVector_surj b
  rw [firstOrderAut_apply,firstOrderAut_apply,dualVector_pair,dualVector_pair]
  apply TrivSqZeroExt.ext
  · simp [firstOrderUnit]
  simp [firstOrderUnit]
  linear_combination h x u

end
end ACSP.Picard.Sim.PEL

