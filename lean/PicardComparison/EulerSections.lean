import EffectiveGenerated
import AmpleTrace

/-! # Euler numbers and sections in degree zero -/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem Euler
open Filter Polynomial FiniteDegree OddCohomology
noncomputable section
set_option maxHeartbeats 2800000
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    {A : Type} [AddCommGroup A] {P : PicardSystem X.left A} {S : PicardProducts X}
    (D : DualVariety P S)
attribute [local instance] PicardProducts.c PicardProducts.a DualVariety.grp
  DualVariety.proper DualVariety.integral DualVariety.groupW



omit [GrpObj X] [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] in
theorem no_sections (a : A) :
    Subsingleton (sheafCohomology (P.rep a) 0) ↔ ∀ s : Γ(P.rep a,⊤), s = 0 := by
  rw [← (forgetGroup X.hom (P.rep a) 0).subsingleton_congr,
    ← (FirstPull.sectionsEquiv X.hom (P.rep a)).toEquiv.subsingleton_congr]
  constructor
  · exact fun h s => h.elim s 0
  · exact fun h => ⟨fun x y => (h x).trans (h y).symm⟩

omit [GrpObj X] [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] in
theorem sections_zero (fin : lineFinite X) (a : A) :
    sections P a = 0 ↔ Subsingleton (sheafCohomology (P.rep a) 0) := by
  have := fin (P.rep a) (P.line _) 0
  rw [sections,(FirstPull.sectionsEquiv X.hom (P.rep a)).finrank_eq]
  exact dimension_zero _ _ _

theorem generated_positive (hom : homogeneous P) (h : A)
    (am : ample (P.rep h)) (gen : generated P h) : 0 < chi P h := by
  have fin := Finiteness.line_finite X am
  apply index_pos hom h am
  intro z
  obtain ⟨n,en,big⟩ := ((high_sections P fin h (serre_vanishing P _ am)).and
    (eventually_ge_atTop 1)).exists
  rw [hom,z,zero_mul,eq_comm,Int.natCast_eq_zero,sections_zero fin,no_sections] at en
  obtain ⟨x⟩ := (inferInstance : Nonempty X.left)
  obtain ⟨s,hx⟩ := gen x
  have cut : cuts P h (locus (P.rep h) s) := ⟨s,rfl⟩
  obtain ⟨w,hw⟩ := cut.power (show 0 < n from big)
  have m : x ∈ locus _ w := hw.symm ▸ (show x ∈ locus (P.rep h) s from hx)
  rw [en w] at m
  exact zero_not_generator (P.line _) x (U := ⊤) trivial m

omit [GrpObj X] [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] in
theorem curve_effective (dim : numericalDimension X = 1) (fin : lineFinite X)
    (a : A) (pos : 0 < chi P a) : ∃ s : Γ(P.rep a,⊤), s ≠ 0 := by
  by_contra! h
  have z := (sections_zero fin a).mpr ((no_sections a).mpr h)
  unfold chi coherentEuler at pos
  rw [dim,Finset.sum_range_succ,Finset.sum_range_one,pow_zero,_root_.one_mul,pow_one,
    dimension,← (FirstPull.sectionsEquiv X.hom (P.rep a)).finrank_eq,
    show Module.finrank k (Sections X.hom (P.rep a) ⊤) = 0 from z] at pos
  norm_num at pos
  exact (Int.natCast_nonneg _).not_gt pos

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.generated_positive
