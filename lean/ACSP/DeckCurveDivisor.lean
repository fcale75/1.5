import ACSP.CurveDivisorFiltration

/-! # The models of all powers from the divisor at infinity -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Inversion HamiltonCurve Pole
open AlgebraicGeometry CategoryTheory MonObj Inversion.ProjectivePair.Cech
open Inversion.ProjectivePair.Cech.OddCohomology LocalFrameMap
noncomputable section
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {C : Over (Spec (CommRingCat.of k))} [GrpObj C]
    (c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ C))
    (B : C.left.Modules) (P : Points k → C.left.Modules)
set_option maxHeartbeats 2000000

variable {H : Type} [AddCommGroup H] (R : H → C.left.Modules) (a : H)


variable [IsProper C.hom] [AlgebraicGeometry.IsIntegral C.left]
    {invC : H →+ H} {δ : H → (Points k →+ H)}
    (reps : PicardRepresentatives c R invC δ)

abbrev originData :=
  OriginDivisor C.hom (fun x => (c (.ofAdd x)).left) (fun n => R (n • a))

include reps in
omit [CharP k 2] [AlgebraicGeometry.IsIntegral C.left] in
theorem curve_frames :
    let E := fun n : ℕ => R (n • a)
    let r := fun x : Points k => (c (.ofAdd x)).left
    Nonempty (∀ n, PointFrames C.hom r (E n)) ∧
      Nonempty (∀ n, TensorPairing (E n) (E 1) (E (n+1))) := by
  intro E r
  have cover (z : C.left) (hz : IsClosed ({z} : Set C.left)) : ∃ x, origin (r x) = z := by
    let t : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ C :=
      Over.homMk (pointOfClosedPoint C.hom z hz) (pointOfClosedPoint_comp C.hom z hz)
    obtain ⟨x,hx⟩ := c.surjective t
    refine ⟨x.toAdd,?_⟩
    change origin (c x).left = z
    rw [hx]
    exact pointOfClosedPoint_apply C.hom z hz _
  let A : ∀ n, PointFrames C.hom r (E n) := by
    intro n
    have line := reps.line (n • a)
    choose W mem t ht using line
    exact ⟨fun x => Over.w (c (.ofAdd x)),fun x => ⟨_,mem _,t _,ht _⟩,cover,reps.line _⟩
  let T : ∀ n, TensorPairing (E n) (E 1) (E (n+1)) := by
    intro n
    let I := Scheme.Modules.pullbackId C.left
    let pair := (reps.add (𝟙 C.left) (n • a) a).some
    unfold E
    rw [one_smul,add_smul,one_smul]
    exact pair.transport (I.app _).symm (I.app _).symm (I.app _)
  exact ⟨⟨A⟩,⟨T⟩⟩

include reps in
theorem sections_of_divisor (divisor : originData c R a) :
    ∃ D : Pole.CoordinateSections k (powers (C := C) R a),
      ∀ n, 0 < n → ∀ x s, D.val n x s = 0 ↔
        ¬ GeneratesNear (R (n • a)) (curvePoint c x) s := by
  have : JacobsonSpace C.left := LocallyOfFiniteType.jacobsonSpace C.hom
  obtain ⟨⟨A⟩,⟨T⟩⟩ := curve_frames c R a reps
  let D := divisor.system A T
  exact ⟨D.filtration (divisor.data A T),fun n _ x s => D.filtration_zero (divisor.data A T) n x s⟩

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
