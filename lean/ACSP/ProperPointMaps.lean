import ACSP.DeckFiniteKernel
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.RingTheory.Unramified.LocalStructure

/-! # Morphisms between proper schemes over the algebraically closed base -/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory MonObj
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k]
    {X Y : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] [IsProper Y.hom]
local notation "S" => Spec (CommRingCat.of k)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

omit [IsAlgClosed k] in
theorem over_proper (f : Y ⟶ X) : IsProper f.left := by
  have : IsProper (f.left ≫ X.hom) := by rw [Over.w]; infer_instance
  exact IsProper.of_comp _ X.hom

theorem proper_ext [IsReduced Y.left] {a b : Y ⟶ X}
    (h : ∀ x : pt ⟶ Y, x ≫ a = x ≫ b) : a = b := by
  have : LocallyOfFiniteType (a.left ≫ X.hom) := by rw [Over.w]; infer_instance
  ext1
  refine ext_of_apply_eq X.hom Set.univ isOpen_univ.isLocallyClosed dense_univ ?_
    ((Over.w a).trans (Over.w b).symm)
  intro y _ hy
  let x : pt ⟶ Y := Over.homMk (pointOfClosedPoint Y.hom y hy)
    (pointOfClosedPoint_comp Y.hom y hy)
  let t : S := IsLocalRing.closedPoint k
  have ex : x.left t = y := pointOfClosedPoint_apply Y.hom y hy t
  rw [← ex]
  exact congrArg (fun z : pt ⟶ X => z.left t) (h x)

theorem proper_surjective (f : Y ⟶ X) (h : ∀ x : pt ⟶ X, ∃ y, y ≫ f = x) :
    Surjective f.left := by
  have := over_proper f
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have closed : IsClosed (Set.range f.left) := f.left.isClosedMap.isClosed_range
  constructor
  intro x
  by_contra bad
  obtain ⟨z,hz,hc⟩ := nonempty_inter_closedPoints
    (show (Set.range f.left)ᶜ |>.Nonempty from ⟨x,bad⟩) closed.isOpen_compl.isLocallyClosed
  let a : pt ⟶ X := Over.homMk (pointOfClosedPoint X.hom z hc)
    (pointOfClosedPoint_comp X.hom z hc)
  obtain ⟨b,e⟩ := h a
  let t : S := IsLocalRing.closedPoint k
  apply hz
  exact ⟨b.left t,(congrArg (fun y : pt ⟶ X => y.left t) e).trans
    (pointOfClosedPoint_apply X.hom z hc t)⟩

theorem etale_quasi_finite {A B : Scheme.{0}} (f : A ⟶ B) [Etale f] :
    LocallyQuasiFinite f := by
  constructor
  intro U hU V hV e
  have a := f.etale_appLE hU hV e
  let _ := (f.appLE U V e).hom.toAlgebra
  have := a.toAlgebra
  exact inferInstanceAs (Algebra.QuasiFinite Γ(B, U) Γ(A, V))

omit [IsAlgClosed k] in
theorem finite_etale_of_composites (f : Y ⟶ X) (g : X ⟶ Y)
    (a : Etale (f ≫ g).left) (b : Etale (g ≫ f).left) :
    IsFinite f.left ∧ Etale f.left := by
  have := over_proper f
  have := over_proper g
  have : Etale (f.left ≫ g.left) := a
  have : Etale (g.left ≫ f.left) := b
  have := FormallyUnramified.of_comp g.left f.left
  have et := Etale.of_comp f.left g.left
  have := etale_quasi_finite f.left
  exact ⟨IsFinite.of_isProper_of_locallyQuasiFinite _,et⟩

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
