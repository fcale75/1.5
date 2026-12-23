import EulerContinuation

/-! # Euler characteristic under endomorphisms, including inseparable maps

No Riemann–Roch formula is used. For isogenies we need a complementary
endomorphism and the degree of multiplication. Nonfinite maps have
degree zero by convention and their pullbacks have zero Euler characteristic.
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
    (D : DualVariety P S) (idx : SymmetricIndex X)
attribute [local instance] PicardProducts.c PicardProducts.a DualVariety.grp
  DualVariety.proper DualVariety.integral DualVariety.groupW


def hasComplements (X : Over (Spec (CommRingCat.of k))) [GrpObj X] : Prop :=
  ∀ (f : X ⟶ X) [IsMonHom f] [IsFinite f.left],
    ∃ (g : X ⟶ X) (_ : IsMonHom g) (m : ℕ), 0 < m ∧ g ≫ f = (𝟙 X)^m ∧ f ≫ g = (𝟙 X)^m

include D idx in
theorem scale_self (amp : HasAmple X) (deg : dilation X) (comp : hasComplements X)
    (f : X ⟶ X) [IsMonHom f] (a : A) :
    chi P (P.pullClass P f.left a) = (degree f.left : ℤ) * chi P a := by
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  have ax := amp
  obtain ⟨_,G,_,R,w,_,aw⟩ := amp
  obtain ⟨h,⟨i⟩⟩ := P.onto (R.rep w) (R.line w)
  have ah : ample (P.rep h) := ⟨G,_,R,w,⟨i.symm⟩,aw⟩
  have hom := index_homogeneous D idx (deg 3 (by decide)) h ah
  by_cases fin : IsFinite f.left
  · by_cases nz : ∃ b, chi P b ≠ 0
    · obtain ⟨b,hb⟩ := nz
      obtain ⟨g,hg,m,pos,gf,fg⟩ := comp f
      have non : chi P (P.pullClass P f.left (P.pullClass P g.left b)) ≠ 0 := by
        rw [← P.pull_comp P P,← Over.comp_left,fg,chi_multiple D hom ax]
        exact mul_ne_zero (by positivity) hb
      exact continue_ample_scale ax _ _ (complementary_ample D idx hom deg f g m pos gf)
        b hb _ non a
    push Not at nz
    rw [nz,nz,mul_zero]
  have z : degree f.left = 0 := by
    by_contra e
    exact fin (of_nonzero e).1
  rw [z,Nat.cast_zero,zero_mul]
  obtain ⟨m,hm⟩ := large_ample P h a ah
  obtain ⟨p,hp⟩ := euler_line (P := P) ax (P.pullClass P f.left h) (P.pullClass P f.left a)
  have ze : p = 0 := by
    apply agree_large m
    intro n hn
    rw [hp,← map_nsmul,← map_add,zero_of_nonfinite P S hom _ (hm n hn) f fin,Int.cast_zero,eval_zero]
  have t := hp 0
  rw [ze,eval_zero,zero_smul,zero_add] at t
  exact Int.cast_eq_zero.mp t.symm

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.scale_self
