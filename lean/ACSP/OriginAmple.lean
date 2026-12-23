import ACSP.OriginAffineLocus
import ACSP.GroupAffinePair

/-! # Ampleness of the origin divisor by opposite translations -/
namespace ACSP.OriginDivisor
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve Polarization
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {C : Over (Spec (CommRingCat.of k))} [GrpObj C] [IsProper C.hom]
    [AlgebraicGeometry.IsIntegral C.left] {A : Type} [AddCommGroup A]
    {c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ C)}
    {R : PicardSystem C.left A} (O : OriginClass c R) (T : PicardProducts C)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

open Inversion.ProjectivePair

omit [CharP k 2] [IsAlgClosed k] [IsProper C.hom] [AlgebraicGeometry.IsIntegral C.left] in
theorem shift_iso (y : pt ⟶ C) : IsIso (rightTranslate y).left := by
  refine ⟨(rightTranslate y⁻¹).left,?_,?_⟩
  · change (rightTranslate y ≫ rightTranslate y⁻¹).left = _
    rw [← translate_mul,mul_inv_cancel,translate_one]
    rfl
  · change (rightTranslate y⁻¹ ≫ rightTranslate y).left = _
    rw [← translate_mul,inv_mul_cancel,translate_one]
    rfl

include T in
theorem opposite (x : Points k) :
    R.pullClass R (rightTranslate (c (.ofAdd x))).left O.base +
    R.pullClass R (rightTranslate (c (.ofAdd (-x)))).left O.base = (2:ℕ) • O.base := by
  have e := O.add T x (-x)
  rw [add_neg_cancel] at e
  unfold OriginClass.delta at e
  rw [ofAdd_zero,map_one,translate_one,Over.id_left,R.pull_id,sub_self] at e
  rw [two_smul]
  apply sub_eq_zero.mp
  rw [show ∀ a b d : A, a+b-(d+d) = a-d+(b-d) from by intros; abel]
  exact e.symm

include T in
theorem ample_origin (H : CubicAffine C.hom (fun x => (c (.ofAdd x)).left))
    (charts : curveCharts c R.rep O.base) : ample (R.rep O.base) := by
  have cut := affine_locus O T H charts
  have : C.left.IsSeparated := by
    rw [Scheme.isSeparated_iff,← terminal.comp_from C.hom]
    infer_instance
  apply (ample_iff R _).mpr
  intro z
  by_cases hz : z ∈ H.A
  · exact ⟨1,one_pos,H.A,hz,H.aff,by rw [one_smul]; exact cut⟩
  obtain ⟨a,ha⟩ := point_specializing (X := C) z
  obtain ⟨w,rfl⟩ := c.surjective a
  have ew : w = 1 := by
    have non : origin (c (.ofAdd w.toAdd)).left ∉ H.A :=
      fun h => hz (ha.mem_open H.A.isOpen h)
    have eq : w.toAdd = 0 := by
      cases hw : w.toAdd with
      | zero => rfl
      | some x y h => rw [hw] at non; exact (non (H.on x y h)).elim
    exact congrArg Multiplicative.ofAdd eq
  subst w
  rw [map_one] at ha
  let Q : Points k := .some 0 0 (finite_zero k)
  let f (x : Points k) := (rightTranslate (c (.ofAdd x))).left
  have mem (x : Points k) (ne : x ≠ 0) : z ∈ f x ⁻¹ᵁ H.A := by
    apply ha.mem_open (H.A.isOpen.preimage (f x).continuous)
    change origin ((1 : pt ⟶ C) ≫ rightTranslate (c (.ofAdd x))).left ∈ H.A
    rw [translate_point,_root_.one_mul]
    cases x with
    | zero => exact (ne rfl).elim
    | some x y h => exact H.on x y h
  have iso (x : Points k) : IsIso (f x) := shift_iso _
  have ne : Q ≠ 0 := by unfold Q; intro h; cases h
  refine ⟨2,by decide,(f Q ⁻¹ᵁ H.A) ⊓ (f (-Q) ⁻¹ᵁ H.A),
    ⟨mem Q ne,mem _ (neg_ne_zero.mpr ne)⟩,
    (H.aff.preimage _).inf (H.aff.preimage _),?_⟩
  rw [← opposite O T Q]
  exact (cut.pull R (f Q)).add (cut.pull R (f (-Q)))

end
end ACSP.OriginDivisor
