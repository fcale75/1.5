import ACSP.TranslationQuotient
import ACSP.DeckMorphismDescent

/-! # Rational points and descent along a separable isogeny -/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory MonObj
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k]
    {X Y : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] [IsProper Y.hom] (f : Y ⟶ X) [Surjective f.left]
local notation "S" => Spec (CommRingCat.of k)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

/-- A nonempty fibre over a rational point has a closed point. -/
theorem lift_proper_point (x : pt ⟶ X) : ∃ y : pt ⟶ Y, y ≫ f = x := by
  let t : S := IsLocalRing.closedPoint k
  have : IsProper (pt).hom := inferInstanceAs (IsProper (𝟙 S))
  have := over_proper x
  have : JacobsonSpace Y.left := LocallyOfFiniteType.jacobsonSpace Y.hom
  have cl : IsClosed ({x.left t} : Set X.left) := by
    have e : Set.range x.left = {x.left t} := by
      ext z
      constructor
      · rintro ⟨u,rfl⟩
        exact congrArg x.left (Subsingleton.elim (α := ↥(Spec (CommRingCat.of k))) u t)
      · rintro rfl
        exact ⟨t,rfl⟩
    rw [← e]
    exact x.left.isClosedMap.isClosed_range
  obtain ⟨y,eq⟩ := f.left.surjective (x.left t)
  obtain ⟨z,hz,cz⟩ := nonempty_inter_closedPoints
    (show (f.left ⁻¹' {x.left t}).Nonempty from ⟨y,eq⟩)
    (cl.preimage f.left.continuous).isLocallyClosed
  let a : pt ⟶ Y := Over.homMk (pointOfClosedPoint Y.hom z cz)
    (pointOfClosedPoint_comp Y.hom z cz)
  refine ⟨a,?_⟩
  ext1
  apply ext_of_apply_closedPoint_eq X.hom (Over.w _) (Over.w _)
  change f.left (pointOfClosedPoint Y.hom z cz t) = x.left t
  exact (congrArg f.left (pointOfClosedPoint_apply Y.hom z cz t)).trans hz

variable [GrpObj X] [GrpObj Y] [IsMonHom f] [Etale f.left]

omit [IsProper Y.hom] in
theorem descend_kernel [QuasiCompact f.left] {A : Type} [AddCommGroup A]
    (v : Multiplicative A ≃* (pt ⟶ Y)) :
    translationQuotient f v (pointKernel f v) := by
  intro a h
  let T := Translations.of_kernel f (pointInclusion f v) (pointInclusion_range f v)
  obtain ⟨b,hb⟩ := T.descends a.left (fun g =>
    congrArg (fun u : Y ⟶ Y => u.left) (h g.toAdd.val g.toAdd.property))
  have over : b ≫ Y.hom = X.hom := by
    apply (cancel_epi f.left).mp
    rw [← Category.assoc,hb,Over.w,Over.w]
  refine ⟨Over.homMk b over,?_⟩
  ext1
  exact hb

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
