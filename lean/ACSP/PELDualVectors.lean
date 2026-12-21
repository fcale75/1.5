import ACSP.PELWeightRestriction
import Mathlib.Algebra.DualNumber

/-! # The two coefficients of a vector over the dual numbers -/
namespace ACSP.Picard.Sim.PEL
noncomputable section
open scoped TensorProduct DualNumber
open TrivSqZeroExt
variable {S V : Type} [CommRing S] [Algebra ℚ S] [AddCommGroup V] [Module ℚ V]
local notation "M" => S ⊗[ℚ] V
local notation "W" => (DualNumber S) ⊗[ℚ] V

def constantVector : (M) →ₗ[ℚ] (W) :=
  TensorProduct.map (inlAlgHom ℚ S S).toLinearMap LinearMap.id

def vectorValue : (W) →ₗ[ℚ] (M) :=
  TensorProduct.map (fstHom ℚ S S).toLinearMap LinearMap.id

def vectorDerivative : (W) →ₗ[ℚ] (M) :=
  TensorProduct.map ((sndHom S S).restrictScalars ℚ) LinearMap.id

def dualVector (x y : M) : W := constantVector x + (ε : DualNumber S) • constantVector y

theorem dual_smul_add (s : DualNumber S) (x y : W) : s • (x+y) = s • x + s • y :=
  smul_add s x y

theorem dualVector_add (x y u v : M) :
    dualVector x y + dualVector u v = dualVector (x+u) (y+v) := by
  simp only [dualVector,map_add,dual_smul_add]
  abel

theorem dualVector_tmul (s t : S) (x : V) :
    dualVector (s ⊗ₜ[ℚ] x) (t ⊗ₜ[ℚ] x) =
      ((inl s + inr t : DualNumber S) ⊗ₜ[ℚ] x) := by
  change (inl s : DualNumber S) ⊗ₜ[ℚ] x + (ε : DualNumber S) •
    ((inl t : DualNumber S) ⊗ₜ[ℚ] x) = _
  rw [TensorProduct.smul_tmul',smul_eq_mul,TensorProduct.add_tmul]
  have h : (ε : DualNumber S) * inl t = inr t := by
    apply TrivSqZeroExt.ext <;> simp
  rw [h]

theorem dualVector_parts (v : W) :
    dualVector (vectorValue v) (vectorDerivative v) = v := by
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,← dualVector_add,hx,hy]
  | tmul s x =>
    change dualVector (s.fst ⊗ₜ[ℚ] x) (s.snd ⊗ₜ[ℚ] x) = _
    rw [dualVector_tmul,inl_fst_add_inr_snd_eq]

theorem constantVector_parts (x : M) :
    vectorValue (constantVector x) = x ∧ vectorDerivative (constantVector x) = 0 ∧
    vectorValue ((ε : DualNumber S) • constantVector x) = 0 ∧
    vectorDerivative ((ε : DualNumber S) • constantVector x) = x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hx
    obtain ⟨k₁,k₂,k₃,k₄⟩ := hy
    simp only [map_add,dual_smul_add,h₁,h₂,h₃,h₄,k₁,k₂,k₃,k₄,add_zero,and_self]
  | tmul s x =>
    change vectorValue ((inl s : DualNumber S) ⊗ₜ[ℚ] x) = _ ∧
      vectorDerivative ((inl s : DualNumber S) ⊗ₜ[ℚ] x) = _ ∧
      vectorValue ((ε : DualNumber S) • ((inl s : DualNumber S) ⊗ₜ[ℚ] x)) = _ ∧
      vectorDerivative ((ε : DualNumber S) • ((inl s : DualNumber S) ⊗ₜ[ℚ] x)) = _
    rw [TensorProduct.smul_tmul',smul_eq_mul]
    have e : (ε : DualNumber S) * inl s = inr s := by
      apply TrivSqZeroExt.ext <;> simp
    rw [e]
    exact ⟨rfl,TensorProduct.zero_tmul _ _,TensorProduct.zero_tmul _ _,rfl⟩

theorem dualVector_value (x y : M) : vectorValue (dualVector x y) = x := by
  rw [dualVector,map_add,(constantVector_parts x).1,(constantVector_parts y).2.2.1,add_zero]

theorem dualVector_derivative (x y : M) : vectorDerivative (dualVector x y) = y := by
  rw [dualVector,map_add,(constantVector_parts x).2.1,(constantVector_parts y).2.2.2,zero_add]

end
end ACSP.Picard.Sim.PEL

