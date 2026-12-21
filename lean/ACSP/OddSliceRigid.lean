import ACSP.OddSliceEvaluation

/-! # The restriction at the origin preserves the rigidification at all levels -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section
variable {k P G : Type} [Field k] [AddCommGroup P] [AddCommGroup G]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (inc₁ : P →+ G) (i : Y ⟶ X)
    {L : X.left.Modules} {N : Y.left.Modules}

set_option maxHeartbeats 1300000
namespace SliceBundle
variable {u inc₁ i} (S : SliceBundle u inc₁ i L N)
    {o : X.left} {s : X.left ⟶ X.left} (D : Atlas X.left s o)
    {w : Y.left} {v : Y.left ⟶ Y.left} (E : Atlas Y.left v w)
    (van : ∀ j, affineAcyclic (bundle L j))
    [CharP k 2] [IsCommMonObj X] [IsMonHom i]


open Scheme.Modules

variable [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsIntegral Y.left]
    (ex : identityPoint X (IsLocalRing.closedPoint k) = o)
    (ey : identityPoint Y (IsLocalRing.closedPoint k) = w)
    (free : locallyFreeOne L) (zeroX : ∀ j, Subsingleton Γ(bundle L j,⊤))
    (zeroY : ∀ j, Subsingleton Γ(bundle N j,⊤))

omit [CharP k 2] in
theorem rigid_target :
    S.RigidAtZero D E (evaluationSheaf D ex free zeroX van) (S.target E ey free zeroY) := by
  intro j
  let e := slice_point (u := u) (inc₁ := inc₁) (i := i)
  let T := (pullback (identityPoint X)).obj L
  exact ⟨(combineImages _ e).inv.app T,S.evaluation_square j,
    PointImage.common_value identity_rat (identity_rat (X := Y)) e
      (PointImage.trivialization (identity_rat (X := X)) free 1)⟩

end SliceBundle
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
