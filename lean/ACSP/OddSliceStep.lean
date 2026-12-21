import ACSP.OddSliceBundle
import ACSP.CechSquareStep

/-! # Restriction to a fiber under transition to a higher level -/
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


omit [CharP k 2] in
theorem atLevel_eq (x y : P) (j : OddIndex) (e : j.n • x = y)
    (h : (sliceAt u inc₁ i x).left ≫ times X j = times Y j ≫ (sliceAt u inc₁ i y).left) :
    S.atLevel x j = squareIso h (S.iso y) := by subst y; rfl

theorem restrict_step {j l : OddIndex} (h : j ≤ l) (x : P) (z : H D L j) :
    S.restrict D E l x (step D L van j l h z) =
      step E N S.levels j l h (S.restrict D E j ((ratio h).n • x) z) := by
  have eq : l.n • x = j.n • ((ratio h).n • x) := by
    have a := congrArg OddIndex.n (ratio_eq h)
    change l.n = (ratio h).n * j.n at a
    rw [a,← mul_smul,_root_.mul_comm]
  have sq := slice_times u inc₁ i x l
  rw [eq] at sq
  unfold restrict
  rw [S.atLevel_eq _ _ l eq sq]
  exact BundleChain.first_transition D (slice_times u inc₁ i x (ratio h))
    (slice_times u inc₁ i ((ratio h).n • x) j) sq (step_eq h) (step_eq h)
    (S.iso _) E (Over.w _) (Over.w _) (Over.w ((𝟙 X)^(ratio h).n))
    (Over.w ((𝟙 Y)^(ratio h).n)) (van l) (S.levels j) (S.levels l) z

end SliceBundle

end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
