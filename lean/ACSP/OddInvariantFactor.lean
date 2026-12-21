import ACSP.OddTargetLift

/-! # A lift on the full bundle supplies the lift on an invariant factor -/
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

variable {b : Y.left ⟶ Y.left} (fixed : identityPoint Y ≫ b = identityPoint Y)

variable {a : X.left ⟶ X.left} (sq : i.left ≫ a = b ≫ i.left)
    {A : OriginData D L} (T : A.FixedLift a)

def factorIso (j : OddIndex) : (pullback b).obj (bundle N j) ≅ bundle N j := by
  have e : (sliceAt u inc₁ i 0).left ≫ a = b ≫ (sliceAt u inc₁ i 0).left := by
    rw [slice_zero,sq]
  exact (pullback b).mapIso (S.atLevel 0 j).symm ≪≫
    compositePull _ rfl ≪≫ compositeIso e (T.iso j) (S.atLevel 0 j)

def factorLift (over : b ≫ Y.hom = Y.hom)
    (comm : ∀ j, b ≫ times Y j = times Y j ≫ b) :
    (S.target E ey free zeroY).FixedLift b :=
  S.targetLift E ey free zeroY fixed over comm (S.factorIso D sq T)

variable [IsProper X.hom] [IsProper Y.hom]
    {B : OriginData E N} (U : B.FixedLift b)
    (R : S.RigidAtZero D E A B)

def pullFixed (sq : i.left ≫ a = b ≫ i.left) :
    ACSP.Inversion.Pull (A.tower van).evaluation (B.tower S.levels).evaluation
      (T.action free van) (U.action S.line S.levels) := by
  refine S.restrictionPull D E van A B R T.over U.over _ _ sq ?_
  intro j
  exact ⟨⟨j,alongSection (T.iso j),T.rigid j,U.iso j,U.rigid j,
    T.action_insert free van j,U.action_insert S.line S.levels j⟩⟩

end SliceBundle
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
