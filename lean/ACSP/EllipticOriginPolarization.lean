import ACSP.PrincipalTranslationFamily

/-! # The divisor of the section from the two charts is the identity with multiplicity one -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap Index
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve PicardSystem
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000
open OddCohomology

variable {k : Type} [Field k]

/-- A degree-one divisor on an elliptic curve gives a principal
polarization. A section has divisor [0] if it vanishes only there
and generates the ideal of sections vanishing there, locally at 0.
The indexing of the rational points and choice of frames are arbitrary. -/
def simpleOriginPolarizes (D : AbelianInvariants k) : Prop :=
  ∀ (E : Over (Spec (CommRingCat.of k))) [GrpObj E] [IsCommMonObj E]
    [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left], D.dim E = 1 →
    ∀ {G : Type} [AddCommGroup G] (v : Multiplicative G ≃*
      (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)) (L : E.left.Modules)
      (B : PointFrames E.hom (fun x : G => (v (.ofAdd x)).left) L) (s : Sections E.hom L ⊤),
      B.ZeroLocus s → B.DividesAtZero s → D.principal (X := E) L

variable [CharP k 2] [IsAlgClosed k] {D : AbelianInvariants k}
    {E : Over (Spec (CommRingCat.of k))} [GrpObj E] [IsProper E.hom]
    [AlgebraicGeometry.IsIntegral E.left] {A : Type} [AddCommGroup A]
    {u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {R : PicardSystem E.left A} (O : OriginClass u R) (T : PicardProducts E)
attribute [local instance] PicardProducts.c PicardProducts.a

include T in
theorem simpleOriginPolarizes.from_charts (pol : simpleOriginPolarizes D)
    (one : D.dim E = 1) (charts : curveCharts u R.rep O.base) :
    D.principal (X := E) (R.rep O.base) := by
  have := SquareZero.comm_of_points u
  have : JacobsonSpace E.left := LocallyOfFiniteType.jacobsonSpace E.hom
  have reps := R.representatives T.double T.triple (T.universal.faces R T.double T.triple) u
  obtain ⟨⟨B⟩,_⟩ := curve_frames u R.rep O.base reps
  let r := fun x : Points k => (u (.ofAdd x)).left
  have b : PointFrames E.hom r (R.rep ((1:ℕ) • O.base)) := B 1
  rw [one_smul] at b
  obtain ⟨s,hs⟩ := charts.exists_section b
  exact pol E one u (R.rep O.base) b s (charts.zero_locus b hs) (charts.simple_zero b hs)

theorem principalClosed.on_curve (cl : principalClosed D)
    (pol : D.principal (X := E) (R.rep O.base)) :
    closedDual u (originEmbedding O T) T R.rep := by
  obtain ⟨j,hj,_⟩ := T.universal.universal R T.double (translationFamily R T.double O.base)
  refine ⟨j,cl E R T.double T.universal O.base pol j hj,?_⟩
  intro x
  have h := classifying_fibre R T.double T.universal _ j hj (u (.ofAdd x))
  rw [translation_fibre] at h
  exact h

end
end ACSP.Inversion.ProjectivePair.Cech
