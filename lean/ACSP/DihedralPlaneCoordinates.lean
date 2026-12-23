import ACSP.DihedralSquareFunctions

/-! # Inversion and shear on the first cohomology of the square -/
namespace ACSP.Inversion.ProjectivePair.Cech.FirstPull
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap BundleChain MonObj
noncomputable section
set_option maxHeartbeats 1800000
variable {k : Type} [Field k] {X Y Z : Over (Spec (CommRingCat.of k))}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
open CategoryTheory.Limits
variable {E : Over (Spec (CommRingCat.of k))} [GrpObj E]
local notation "π₁" => (prod.fst : E ⨯ E ⟶ E)
local notation "π₂" => (prod.snd : E ⨯ E ⟶ E)

variable (basis : k ≃ₗ[k] functionsSpace E) (full : Function.Surjective (twoPulls E))

def coordinates : (k × k) ≃ₗ[k] functionsSpace (E ⨯ E) :=
  (basis.prodCongr basis).trans (LinearEquiv.ofBijective (twoPulls E)
    ⟨twoPulls_injective,full⟩)

theorem coordinates_apply (w : k × k) :
    coordinates basis full w = pre π₁ (basis w.1) + pre π₂ (basis w.2) := rfl

include full

theorem pre_inv (v : X ⟶ E) (w : functionsSpace E) :
    pre (v⁻¹) w = - pre v w := by
  have h := pre_mul full v v⁻¹ w
  rw [mul_inv_cancel,pre_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem pre_sq (v : X ⟶ E) (w : functionsSpace E) :
    pre (v^2) w = pre v w + pre v w := by rw [pow_two,pre_mul full]

variable {g : E ⨯ E ⟶ E ⨯ E}

theorem pre_reflection (a : g ≫ π₁ = π₁) (b : g ≫ π₂ = π₂⁻¹) (w : k × k) :
    pre g (coordinates basis full w) = coordinates basis full (w.1,-w.2) := by
  rw [coordinates_apply,coordinates_apply,map_add,← pre_comp,← pre_comp,a,b,pre_inv full]
  simp only [map_neg]

theorem pre_shear (a : g ≫ π₁ = π₁ * π₂^2) (b : g ≫ π₂ = π₂) (w : k × k) :
    pre g (coordinates basis full w) = coordinates basis full (w.1,w.2+2*w.1) := by
  rw [coordinates_apply,coordinates_apply,map_add,← pre_comp,← pre_comp,a,b,
    pre_mul full,pre_sq full]
  simp only [two_mul,map_add]
  abel

end
end ACSP.Inversion.ProjectivePair.Cech.FirstPull
