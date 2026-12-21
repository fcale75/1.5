import ACSP.OddProductRatios
import ACSP.OddSliceCover

/-! # All maps to the direct image come from sections on the first factor -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section
variable {k P G : Type} [Field k] [AddCommGroup P] [AddCommGroup G]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (inc₁ : P →+ G) (i : Y ⟶ X)
    {L : X.left.Modules} {N : Y.left.Modules}

set_option maxHeartbeats 1600000
variable (p : X ⟶ Y) [IsMonHom p] (split : i ≫ p = 𝟙 Y)
    (kill : ∀ x, u (.ofAdd (inc₁ x)) ≫ p = 1)

namespace SliceBundle
variable {u inc₁ i} (S : SliceBundle u inc₁ i L N)
    {o : X.left} {s : X.left ⟶ X.left} (D : Atlas X.left s o)
    {w : Y.left} {v : Y.left ⟶ Y.left} (E : Atlas Y.left v w)
    (ac : affineAcyclic L) [CharP k 2]

open ACSP.Arithmetic.HamiltonSplit Scheme.Modules BundleChain
variable {S p split kill E} {B : BasisAtZero Y.hom N E}
    {D₁ : LocalFunctions.FirstBundle k P}
    (C : S.ChartProduct p split kill E (D₁.functions.value D₁.M) B)
    [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]

variable [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    (ex : identityPoint X (IsLocalRing.closedPoint k) = o)
    (ey : identityPoint Y (IsLocalRing.closedPoint k) = w)
    (free : locallyFreeOne L) (zero : ∀ j, Subsingleton Γ(bundle L j,⊤))
    (van : ∀ j, affineAcyclic (bundle L j))

namespace ChartProduct


variable (reg : RegularAlong X.hom
    (fun x => (sliceAt u inc₁ i x).left B.basePoint) D₁.functions)

variable [IsAlgClosed k] (e : AddMonoid.End G)
    (pr : ∀ z, u (.ofAdd z) ≫ p ≫ i = u (.ofAdd (z - e z)))
    (onto : ∀ z, ∃ x, inc₁ x = e z)

include free reg pr onto in
omit [CharP k 2] in
theorem complete : Function.Surjective C.multiply := by
  have := LocallyOfFiniteType.jacobsonSpace X.hom
  intro m
  obtain ⟨y,hy⟩ := C.recognize free reg (onSections Y.hom m _ B.τ)
  refine ⟨y,?_⟩
  apply detect_slices free S.line (fun x => (sliceAt u inc₁ i x).left) S.iso
    (slice_cover u inc₁ i p e pr onto) (slice_section u inc₁ i p split kill)
  intro x
  let d := (S.sectionAt p split kill x).eval
  have h : C.multiply y ≫ d = m ≫ d := by
    rw [line_fiber_scalar B (line_of_free S.line) (C.multiply y ≫ d),
      line_fiber_scalar B (line_of_free S.line) (m ≫ d)]
    apply congrArg (scalarMap Y.hom N)
    change rowAtOrigin B d (onSections Y.hom (C.multiply y) _ B.τ) =
      rowAtOrigin B d (onSections Y.hom m _ B.τ)
    rw [C.local_eq]
    exact (hy x).symm
  apply (cancel_mono ((pushforwardId Y.left).hom.app N)).mp
  simp only [chain,Category.assoc,combineImages,Iso.trans_hom,NatTrans.comp_app]
  exact h

end ChartProduct
end SliceBundle
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
