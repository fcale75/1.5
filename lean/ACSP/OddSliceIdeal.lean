import ACSP.CechRigidSquare
import ACSP.OddSliceLimit
import ACSP.OddOriginData

/-! # Restriction on the ideal of the origin at finite odd levels -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section
variable {k P G : Type} [Field k] [AddCommGroup P] [AddCommGroup G]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (inc₁ : P →+ G) (i : Y ⟶ X)
    {L : X.left.Modules} {N : Y.left.Modules}

set_option maxHeartbeats 800000
namespace SliceBundle
variable {u inc₁ i} (S : SliceBundle u inc₁ i L N)
    {o : X.left} {s : X.left ⟶ X.left} (D : Atlas X.left s o)
    {w : Y.left} {v : Y.left ⟶ Y.left} (E : Atlas Y.left v w)
    (van : ∀ j, affineAcyclic (bundle L j))
    [CharP k 2] [IsCommMonObj X] [IsMonHom i]


variable (A : OriginData D L) (B : OriginData E N)

def RigidAtZero : Prop :=
  ∀ j, (A.point j).Rigid (B.point j) (alongSection (S.atLevel 0 j))

variable (R : S.RigidAtZero D E A B)

def idealAt (j : OddIndex) : A.M j →ₗ[k] B.M j :=
  pullFirstOver (Over.w (sliceAt u inc₁ i 0)) D E (B.acyclic j) (R j).ideal

include R in
theorem ideal_step {j l : OddIndex} (h : j ≤ l) (z : A.M j) :
    S.idealAt D E A B R l (A.move j l h z) =
       B.move j l h (S.idealAt D E A B R j z) := by
  have sq (m : OddIndex) :
      (sliceAt u inc₁ i 0).left ≫ times X m = times Y m ≫ (sliceAt u inc₁ i 0).left :=
    by simpa only [smul_zero] using slice_times u inc₁ i 0 m
  refine PointSequence.Rigid.pull_square (A.rigid h) (R l) (R j) (B.rigid h)
    (sq (ratio h)) ?_ (Over.w ((𝟙 X)^(ratio h).n)) (Over.w (sliceAt u inc₁ i 0))
    (Over.w (sliceAt u inc₁ i 0)) (Over.w ((𝟙 Y)^(ratio h).n))
    (A.acyclic l) (B.acyclic j) (B.acyclic l) z
  rw [S.atLevel_eq 0 0 l (smul_zero _) (sq l),S.atLevel_eq 0 0 j (smul_zero _) (sq j)]
  exact BundleChain.transition (sq (ratio h)) (sq j) (sq l) (step_eq h) (step_eq h) (S.iso 0)

end SliceBundle
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
