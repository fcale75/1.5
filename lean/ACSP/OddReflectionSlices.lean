import ACSP.OddSliceCover

/-! # The reflection fixing the first factor acts by inversion on every slice -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section
variable {k P G : Type} [Field k] [AddCommGroup P] [AddCommGroup G]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (inc₁ : P →+ G) (i : Y ⟶ X) (p : X ⟶ Y)
    (e : AddMonoid.End G)
    (proj : ∀ z, u (.ofAdd z) ≫ p ≫ i = u (.ofAdd (z - e z)))

set_option maxHeartbeats 1000000

variable [IsProper X.hom] [IsReduced X.left] [IsAlgClosed k]
    (split : i ≫ p = 𝟙 Y) (idem : ∀ z, e (e z) = e z)
    (fixed : ∀ x, e (inc₁ x) = inc₁ x)
    (a : X ⟶ X) (act : ∀ z, u (.ofAdd z) ≫ a = u (.ofAdd ((e z + e z) - z)))

include idem act in
theorem reflection_twice : a.left ≫ a.left = 𝟙 X.left := by
  apply detect u (a ≫ a) (𝟙 X)
  intro z
  rw [← Category.assoc,act,act,map_sub e,map_add e,idem,add_sub_cancel_right,
    sub_sub_cancel,Category.comp_id]

variable [IsMonHom i]

include split proj idem act in
theorem reflection_project : a.left ≫ p.left = p.left ≫ inverseMap Y := by
  have h : (a ≫ p) ≫ i = (p ≫ (𝟙 Y)⁻¹) ≫ i := by
    ext1
    apply detect u
    intro z
    rw [Category.assoc,← Category.assoc,act,proj,map_sub e,map_add e,idem,
      add_sub_cancel_right,GrpObj.comp_inv,Category.comp_id,GrpObj.inv_comp,
      GrpObj.comp_inv,proj]
    rw [show e z + e z - z - e z = -(z - e z) by abel,ofAdd_neg,map_inv]
  have t := congrArg (fun f => f ≫ p) h
  rw [Category.assoc _ i p,Category.assoc _ i p,split,Category.comp_id,Category.comp_id] at t
  exact congrArg (fun f : X ⟶ Y => f.left) t

variable [IsMonHom p]
include split proj idem act fixed in
omit [IsMonHom i] in
theorem reflection_slice (x : P) :
    (sliceAt u inc₁ i x).left ≫ a.left = inverseMap Y ≫ (sliceAt u inc₁ i x).left := by
  let d := sliceAt u inc₁ i x
  have h : p ≫ d ≫ a = p ≫ (𝟙 Y)⁻¹ ≫ d := by
    ext1
    apply detect u
    intro z
    rw [← Category.assoc p,← Category.assoc,slice_point u inc₁ i p e proj,act,
      map_add e,map_sub e,idem,sub_self,zero_add,fixed]
    rw [← Category.assoc p,GrpObj.comp_inv,Category.comp_id,← Category.assoc,
      GrpObj.comp_inv,← GrpObj.inv_comp,← map_inv,← ofAdd_neg,Category.assoc,slice_point u inc₁ i p e proj,
      map_neg e]
    congr 2
    abel
  have t := congrArg (fun f => i ≫ f) h
  rw [← Category.assoc i p,← Category.assoc i p,split,Category.id_comp,Category.id_comp] at t
  exact congrArg (fun f : Y ⟶ X => f.left) t

end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
