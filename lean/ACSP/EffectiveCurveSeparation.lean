import ACSP.EffectiveCurveMove

/-! # The degree-one class distinguishes translations of the origin -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Inversion HamiltonCurve ProjectivePair
open AlgebraicGeometry CategoryTheory MonObj Inversion.ProjectivePair.Cech
open Inversion.ProjectivePair.Cech.OddCohomology LocalFrameMap PicardSystem TopologicalSpace
noncomputable section
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {C : Over (Spec (CommRingCat.of k))} [GrpObj C]
    (c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ C))
    {A : Type} [AddCommGroup A] (P : PicardSystem C.left A)
    [IsProper C.hom] [AlgebraicGeometry.IsIntegral C.left]
set_option maxHeartbeats 2200000
namespace Divisor

attribute [local instance] PicardProducts.c PicardProducts.a
variable (S : PicardProducts C) {a : A}

include S in
theorem vanishes (H : curveCharts c P.rep a) (s : Cech.Sections C.hom (P.rep a) ⊤) :
    valAt c P a 0 s = 0 := by
  have : JacobsonSpace C.left := LocallyOfFiniteType.jacobsonSpace C.hom
  have reps := P.representatives S.double S.triple (S.universal.faces P S.double S.triple) c
  obtain ⟨_,⟨T⟩⟩ := curve_frames c P.rep a reps
  let E := fun n : ℕ => P.rep (n • a)
  let B := fun n : ℕ => frames c P (n • a)
  have H₁ : OriginChart C.hom (points c) (E 1) := by
    unfold E
    rw [one_smul]
    exact H
  obtain ⟨u,hu⟩ := H₁.exists_section (B 1)
  let D : SectionPowers C.hom (points c) E := ⟨B,T,u,H₁.zero_locus (B 1) hu⟩
  have simple := H₁.simple_zero (B 1) hu
  obtain ⟨v,w,hx,hy⟩ := H₁.coordinate_sections D hu
  revert s
  rw [← one_smul ℕ a]
  intro t
  obtain ⟨d,hd⟩ := D.span_from_xy simple v w hx hy t
  have h : valAt c P ((1:ℕ) • a) 0 u = 0 := (H₁.zero_locus (B 1) hu).1
  change t = d • (show Cech.Sections C.hom (P.rep ((1:ℕ) • a)) ⊤ from u) at hd
  rw [hd,map_smul,h,smul_zero]

include S in
theorem separates (H : curveCharts c P.rep a) :
    Function.Injective fun x => tr c P x a := by
  have : JacobsonSpace C.left := LocallyOfFiniteType.jacobsonSpace C.hom
  obtain ⟨u,hu⟩ := H.exists_section (frames c P a)
  have zero := H.zero_locus (frames c P a) hu
  intro x y h
  by_contra ne
  have e : tr c P (x-y) a = a := by
    have g := congrArg (tr c P (-y)) (show tr c P x a = tr c P y a from h)
    rw [cancel] at g
    unfold tr at g ⊢
    rw [← P.pull_comp P P,← Over.comp_left,← translate_mul,← map_mul,
      ← ofAdd_add,add_comm,← sub_eq_add_neg] at g
    exact g
  have nz : ∃ s : Cech.Sections C.hom (P.rep (tr c P (x-y) a)) ⊤,
      valAt c P (tr c P (x-y) a) 0 s ≠ 0 := by
    obtain ⟨t,ht⟩ := move c P a u (x-y)
    exact ⟨t,(ht 0).mpr (by rw [zero_add]; exact zero.2 _ (sub_ne_zero.mpr ne))⟩
  rw [e] at nz
  obtain ⟨t,ht⟩ := nz
  exact ht (vanishes c P S H t)

end Divisor
end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
