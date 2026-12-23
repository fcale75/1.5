import EulerLower

/-! # Twisting by a globally generated line bundle increases the Euler number

Multiplication by a section which generates on a nonempty open gives an
injection on global sections. Apply it repeatedly to high powers, then
use Serre vanishing and homogeneity to divide out the common power.
-/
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



omit [CharP k 2] [GrpObj X] in
theorem sections_step (fin : lineFinite X) (a h : A) (gen : generated P h) :
    sections P a ≤ sections P (a + h) := by
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨l,hl⟩ := generating_list P gen
  obtain ⟨x⟩ := (inferInstance : Nonempty X.left)
  obtain ⟨s,_,U,hx,fr⟩ := hl x
  let f := multiply (P.product a h) s
  have := finite_sections P fin (a+h)
  apply LinearMap.finrank_le_finrank_of_injective (f := onSections X.hom f ⊤)
  intro u v e
  apply global_res (P.line a) (show (U : Set X.left).Nonempty from ⟨x,hx⟩)
  apply (multiply_near (P.product a h) s fr (le_refl U)).injective
  change f.app U _ = f.app U _
  rw [LocalFrameMap.naturality,LocalFrameMap.naturality]
  exact congrArg (LocalFrameMap.res _ (show U ≤ ⊤ from le_top)) e

theorem ample_increasing (hom : homogeneous P) (a h : A)
    (am : ample (P.rep a)) (gen : generated P h) (m : ℕ) :
    chi P a ≤ chi P (m • h + a) := by
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  have amp (t : ℕ) : ample (P.rep (t • h + a)) := by
    induction t with
    | zero => simpa using am
    | succ t ih =>
      rw [succ_nsmul,add_right_comm]
      exact ample_generated P _ _ ih gen
  have fin := Finiteness.line_finite X am
  have low := high_sections P fin _ (serre_vanishing P a am)
  have high := high_sections P fin _ (serre_vanishing P _ (amp m))
  obtain ⟨n,⟨lo,hi⟩,big⟩ := ((low.and high).and (eventually_ge_atTop 1)).exists
  have mono (t : ℕ) : sections P (n • a) ≤ sections P (t • h + n • a) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [succ_nsmul,add_right_comm]
      exact le_trans ih (sections_step fin _ h gen)
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℤ)^numericalDimension X by positivity)
  rw [← hom,← hom,lo,hi,nsmul_add,smul_smul]
  exact_mod_cast mono (n*m)

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.ample_increasing
