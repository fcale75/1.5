import ACSP.HurwitzTraceMultiplier
import ACSP.WeilSimilitude

/-! # Equal traces give a change of additive character and an inner conjugation -/
namespace ACSP.Hurwitz.SymplecticTrace
open Matrix Sp
noncomputable section
variable {I K Γ : Type} [Fintype I] [DecidableEq I] [Field K] [Group Γ]
local notation "M₀" => Matrix (I ⊕ I) (I ⊕ I) K
local notation "G₀" => GroupSp I K
local notation "V₀" => Vec I K
variable {ρ τ : Γ →* GroupSp I K}
    (full : Function.Surjective ρ)
    (eq : ∀ x, (ρ x).val.trace = (τ x).val.trace)
open Sp.Parameter

theorem scale_factor (P : M₀) (c : Kˣ) (hc : Pᵀ * J I K * P = c.val • J I K) :
    ∃ u : G₀, ∀ x : V₀, act u x = P *ᵥ scale c⁻¹ x := by
  have mult (x y : V₀) : form (P *ᵥ x) (P *ᵥ y) = c.val * form x y := by
    unfold form
    rw [← vecMul_transpose,dotProduct_mulVec (x ᵥ* Pᵀ),← dotProduct_mulVec,
      ← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,hc,smul_mulVec,dotProduct_smul]
    rfl
  let f := (Matrix.toLin' P).comp (scale c⁻¹)
  have pres : ∀ x y, form (f x) (f y) = form x y := by
    intro x y
    change form (P *ᵥ scale c⁻¹ x) (P *ᵥ scale c⁻¹ y) = _
    rw [mult,multiplier,← mul_assoc,Units.mul_inv,one_mul]
  exact ⟨⟨_,Hermitian.RowModel.symplectic_of_preserves f pres⟩,fun x =>
    LinearMap.toMatrix'_mulVec f x⟩

include full eq in
theorem conjugacy [Finite K] (j : I ⊕ I) :
    ∃ (u : G₀) (c : Kˣ), ∀ x, τ x = u * change c (ρ x) * u⁻¹ := by
  obtain ⟨P,c,hc,comm⟩ := similitude full eq j
  obtain ⟨u,hu⟩ := scale_factor P c hc
  refine ⟨u,c,fun x => ?_⟩
  apply (eq_mul_inv_iff_mul_eq).mpr
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  change act (τ x * u) (basis K i) = act (u * transfer c (ρ x)) (basis K i)
  rw [act_mul,act_mul,hu,hu,transfer_act,undo]
  unfold act
  rw [mulVec_mulVec,mulVec_mulVec,comm]

end
end ACSP.Hurwitz.SymplecticTrace
