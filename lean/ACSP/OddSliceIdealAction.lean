import ACSP.OddSliceIdealLimit
import ACSP.CechRigidDiagram
import ACSP.OddOriginPull
import ACSP.OppositePoints

/-! # Intertwining the two actions on restrictions of the ideal sheaf -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section
variable {k P G : Type} [Field k] [AddCommGroup P] [AddCommGroup G]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (inc₁ : P →+ G) (i : Y ⟶ X)
    {L : X.left.Modules} {N : Y.left.Modules}

set_option maxHeartbeats 1800000
namespace SliceBundle
variable {u inc₁ i} (S : SliceBundle u inc₁ i L N)
    {o : X.left} {s : X.left ⟶ X.left} (D : Atlas X.left s o)
    {w : Y.left} {v : Y.left ⟶ Y.left} (E : Atlas Y.left v w)
    (van : ∀ j, affineAcyclic (bundle L j))
    [CharP k 2] [IsCommMonObj X] [IsMonHom i]


variable (A : OriginData D L) (B : OriginData E N)

variable (R : S.RigidAtZero D E A B)

open scoped Classical
local notation "U" => A.tower van
local notation "V" => B.tower S.levels

variable [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]
    {a : X.left ⟶ X.left} {b : Y.left ⟶ Y.left}
    (ha : a ≫ X.hom = X.hom) (hb : b ≫ Y.hom = Y.hom)
    (sq : i.left ≫ a = b ≫ i.left)
    {j l : OddIndex}
    {α : bundle L j ⟶ (Scheme.Modules.pushforward a).obj (bundle L l)}
    (ra : (A.point j).Rigid (A.point l) α)
    (β : (Scheme.Modules.pullback b).obj (bundle N j) ≅ bundle N l)
    (rb : (B.point j).Rigid (B.point l) (alongSection β))

include sq in
theorem ideal_action (x : A.M j) :
    S.idealAt D E A B R l (A.pullIdeal ha ra x) =
      B.pullIdeal hb rb (S.idealAt D E A B R j x) := by
  have e : (sliceAt u inc₁ i 0).left ≫ a = b ≫ (sliceAt u inc₁ i 0).left := by
    rw [slice_zero,sq]
  have rat := Over.w (1 : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y)
  exact PointSequence.Rigid.pull_square ra (R l) (R j) rb e
    (PointSequence.Rigid.chain_equal ra (R l) (R j) rb e rat
      (free_bundle N S.line l) (S.atLevel 0 j) β rfl rfl)
    ha (Over.w (sliceAt u inc₁ i 0)) (Over.w (sliceAt u inc₁ i 0)) hb
    (A.acyclic l) (B.acyclic j) (B.acyclic l) x

end SliceBundle
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
