import ACSP.PELDefinitePlace
import ACSP.PELTestAction

/-! # The variable place in a Witt basis -/
namespace ACSP.Picard.Sim.PEL
open Matrix NegativeLines
open scoped ComplexConjugate Matrix
noncomputable section
local notation "ι" => Complex.I
open QuasiSplit
variable {c : Fin 3 → ℝ} (e : V ≃ₗ[ℂ] V)
  (eq : ∀ x y, pair (e x) (e y) = herm c x y)

theorem pair_in_basis (R : GL (Fin 3) ℂ)
    (h : pullForm R (witt (1:ℂ)) = diagonal (fun i => (c i : ℂ))) (x y : V) :
    pair (Geometric.onColumns R x) (Geometric.onColumns R y) = herm c x y := by
  have u : conj ∘ (R.val *ᵥ y) = (starRingEnd ℂ).mapMatrix R.val *ᵥ (conj ∘ y) :=
    funext fun i => RingHom.map_mulVec _ _ _ i
  change pair (R.val *ᵥ x) (R.val *ᵥ y) = _
  unfold pullForm at h
  rw [pair_matrix,u,← vecMul_transpose,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,h]
  simp only [dotProduct,mulVec_diagonal,Function.comp_apply,herm]

include eq in
theorem to_witt {L : V → V} (h : Compatible c L) :
    Polarizing (fun x => e (L (e.symm x))) := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro x y
    rw [map_add,h.linear.map_add,map_add]
  · intro r x
    rw [map_smul,h.linear.map_smul,map_smul]
  · intro x
    rw [e.symm_apply_apply,h.square,map_neg,e.apply_symm_apply]
  · intro x y
    obtain ⟨u,rfl⟩ := e.surjective x
    obtain ⟨v,rfl⟩ := e.surjective y
    rw [e.symm_apply_apply,e.symm_apply_apply,eq,eq]
    have p := h.preserves u (L v)
    rw [h.square,herm,herm] at p
    simp only [Pi.neg_apply,map_neg,mul_neg,Finset.sum_neg_distrib] at p
    exact neg_eq_iff_eq_neg.mp p
  intro x hx
  obtain ⟨u,rfl⟩ := e.surjective x
  rw [e.symm_apply_apply,eq]
  exact h.positive u (fun z => hx (z ▸ e.map_zero))

include eq in
theorem from_witt (L : Structures) :
    Compatible c (fun x => e.symm (L.val (e x))) := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro x y
    rw [map_add,L.property.linear.map_add,map_add]
  · intro r x
    rw [map_smul,L.property.linear.map_smul,map_smul]
  · intro x
    rw [e.apply_symm_apply,L.property.square,map_neg,e.symm_apply_apply]
  · intro x y
    rw [← eq,← eq,e.apply_symm_apply,e.apply_symm_apply,L.property.skew,L.property.square]
    simp only [pair,Pi.neg_apply,map_neg,mul_neg]
    ring
  intro x hx
  rw [← eq,e.apply_symm_apply]
  exact L.property.positive _ ((map_ne_zero_iff _ e.injective).mpr hx)

def wittEquiv (eq : ∀ x y, pair (e x) (e y) = herm c x y) :
    {L : V → V // Compatible c L} ≃ₜ Structures where
  toFun L := ⟨_,to_witt e eq L.property⟩
  invFun L := ⟨_,from_witt e eq L⟩
  left_inv L := Subtype.ext (funext fun x => by simp)
  right_inv L := Subtype.ext (funext fun x => by simp)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun x =>
      e.toLinearMap.continuous_of_finiteDimensional.comp ((continuous_apply (e.symm x)).comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun x =>
      e.symm.toLinearMap.continuous_of_finiteDimensional.comp ((continuous_apply (e x)).comp continuous_subtype_val)

end
end ACSP.Picard.Sim.PEL
