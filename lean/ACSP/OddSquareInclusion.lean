import ACSP.OddSliceEvaluation
import ACSP.OddInitialIdeal

/-! # The initial class in the complementary factor with the common choice of fibre -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section
variable {k P G : Type} [Field k] [AddCommGroup P] [AddCommGroup G]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (inc₁ : P →+ G) (i : Y ⟶ X)
    {L : X.left.Modules} {N : Y.left.Modules}

set_option maxHeartbeats 2400000
namespace SliceBundle
variable {u inc₁ i} (S : SliceBundle u inc₁ i L N)
    {o : X.left} {s : X.left ⟶ X.left} (D : Atlas X.left s o)
    {w : Y.left} {v : Y.left ⟶ Y.left} (E : Atlas Y.left v w)
    (van : ∀ j, affineAcyclic (bundle L j))
    [CharP k 2] [IsMonHom i]


open Scheme.Modules


variable [AlgebraicGeometry.IsIntegral Y.left] [IsProper Y.hom] [IsAlgClosed k]
    [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from Y.left))]
    (ey : identityPoint Y (IsLocalRing.closedPoint k) = w)
    (free : locallyFreeOne L) (zero : ∀ j, Subsingleton Γ(bundle N j,⊤))
    {phi : N ⟶ (pushforward v).obj N} {over : v ≫ Y.hom = Y.hom} {inv : v ≫ v = 𝟙 _}
    (C : SquareChart phi E over) (lin : Linearized phi inv)
    (atPt : C.point ≫ (E.affine w).fromSpec = identityPoint Y)
    (idx : indexOne Y.hom N E) (only : OnlyOrigin Y.hom v w)
local notation "V" => geometricCover C lin idx only
local notation "A" => SliceBundle.target S E ey free zero
local notation "U" => OriginData.tower S.levels (A)

include atPt in
theorem initial_inclusion (T : (A).FixedLift v) (Q : (V).Square) :
    ∃ (J : ACSP.Inversion.Pull Q.seq (U).evaluation (V).onIdeal (T.action S.line S.levels))
      (base : (V).H ≃ₗ[k] firstCohomology Y.hom E N),
      ∀ x, inc E N S.levels 1 (fromBase E N S.levels 1 (base x)) = J.classes x := by
  let a : PointSequence Y.hom E
      (PointImage.sequence (OddCohomology.atOrigin S.evaluationMap 1)) := (A).point 1
  let j : N ≅ bundle N 1 := by
    unfold bundle times
    rw [OddIndex.n_one,pow_one]
    exact ((pullbackId Y.left).app N).symm
  obtain ⟨b,H,h⟩ := a.square_comparison C lin S.line atPt idx only
    (free_bundle N S.line 1) (T.rigid 1) ((A).acyclic 1) j (T.iso 1) rfl Q
  have bij : Function.Bijective H.classes := by
    rw [h]
    refine ⟨firstMap_injective_iso E _,fun y => ⟨firstMap Y.hom E b.inv y,?_⟩⟩
    exact (firstMap_comp Y.hom E b.inv b.hom y).trans (by rw [b.inv_hom_id,firstMap_identity])
  let e := (LinearEquiv.ofBijective H.classes bij).trans
    (LinearEquiv.ofBijective _ (fromBase_bijective E N S.levels)).symm
  exact ⟨(A).initialPull S.line S.levels T H,e,(A).initial_class S.line S.levels T H⟩

end SliceBundle
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology

