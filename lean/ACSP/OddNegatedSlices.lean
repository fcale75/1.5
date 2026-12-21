import ACSP.OddSliceCover

/-! # Inverting the first factor sends the slice at x to the slice at -x -/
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
    (a : X ⟶ X) (act : ∀ z, u (.ofAdd z) ≫ a = u (.ofAdd (z - (e z + e z))))

include idem act in
theorem first_twice : a.left ≫ a.left = 𝟙 X.left := by
  apply detect u (a ≫ a) (𝟙 X)
  intro z
  rw [← Category.assoc,act,act,map_sub e,map_add e,idem,Category.comp_id]
  congr 2
  abel

include split proj idem act in
omit [GrpObj Y] in
theorem first_project : a.left ≫ p.left = p.left := by
  have h : (a ≫ p) ≫ i = p ≫ i := by
    ext1
    apply detect u
    intro z
    rw [Category.assoc,← Category.assoc,act,proj,proj,map_sub e,map_add e,idem]
    congr 2
    abel
  have t := congrArg (fun f => f ≫ p) h
  rw [Category.assoc _ i p,Category.assoc _ i p,split,Category.comp_id,Category.comp_id] at t
  exact congrArg (fun f : X ⟶ Y => f.left) t

include split proj idem act fixed in
omit [GrpObj Y] in
theorem first_slice (x : P) :
    (sliceAt u inc₁ i x).left ≫ a.left = (sliceAt u inc₁ i (-x)).left := by
  have h : p ≫ sliceAt u inc₁ i x ≫ a = p ≫ sliceAt u inc₁ i (-x) := by
    ext1
    apply detect u
    intro z
    rw [← Category.assoc p,← Category.assoc,slice_point u inc₁ i p e proj,act,
      map_add e,map_sub e,idem,sub_self,zero_add,fixed,slice_point u inc₁ i p e proj,map_neg]
    congr 2
    abel
  have t := congrArg (fun f => i ≫ f) h
  rw [← Category.assoc i p,← Category.assoc i p,split,Category.id_comp,Category.id_comp] at t
  exact congrArg (fun f : Y ⟶ X => f.left) t

end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
