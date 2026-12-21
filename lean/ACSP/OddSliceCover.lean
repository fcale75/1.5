import ACSP.OddSliceProduct
import ACSP.OddPartialInversions

/-! # The translates of the complementary factor cover all closed points -/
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

include proj in
omit [GrpObj Y] in
theorem slice_point (z : G) (x : P) :
    u (.ofAdd z) ≫ p ≫ sliceAt u inc₁ i x = u (.ofAdd (z - e z + inc₁ x)) := by
  rw [sliceAt,← Category.assoc p,← Category.assoc,proj,translate_point,ofAdd_add,map_mul]

variable [IsProper X.hom] [IsAlgClosed k]
    (onto : ∀ z, ∃ x, inc₁ x = e z)

include proj onto in
omit [GrpObj Y] in
theorem slice_cover (a : X.left) (ha : IsClosed ({a} : Set X.left)) :
    ∃ x y, (sliceAt u inc₁ i x).left y = a := by
  let b : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X :=
    Over.homMk (pointOfClosedPoint X.hom a ha) (pointOfClosedPoint_comp X.hom a ha)
  obtain ⟨z,hz⟩ := u.surjective b
  obtain ⟨x,hx⟩ := onto z.toAdd
  have h := slice_point u inc₁ i p e proj z.toAdd x
  rw [hx,sub_add_cancel] at h
  change u z ≫ p ≫ sliceAt u inc₁ i x = u z at h
  rw [hz] at h
  refine ⟨x,(b ≫ p).left (IsLocalRing.closedPoint k),?_⟩
  rw [← Category.assoc] at h
  exact (congrArg (fun f : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X => f.left (IsLocalRing.closedPoint k)) h).trans
    (pointOfClosedPoint_apply X.hom a ha _)

end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
