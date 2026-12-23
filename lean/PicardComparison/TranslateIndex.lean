import SymmetricLaws
import TraceDescent

/-! # Translating a class of nonzero Euler characteristic to a symmetric one

Once the degree formula is proved, the polarization is surjective.
It therefore realizes the correction by a point of the dual as an
actual translation, which preserves all cohomology groups.
-/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.Index Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem Euler FiniteDegree
noncomputable section
set_option maxHeartbeats 2700000
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    {A : Type} [AddCommGroup A] {P : PicardSystem X.left A} {S : PicardProducts X}
    (D : DualVariety P S)
attribute [local instance] PicardProducts.c PicardProducts.a DualVariety.grp
  DualVariety.proper DualVariety.integral DualVariety.groupW

structure PairIndex (X : Over (Spec (CommRingCat.of k))) [GrpObj X]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] : Prop where
  index : ∀ {A : Type} [AddCommGroup A] (P : PicardSystem X.left A) (h : A),
    ample (P.rep h) → P.pullClass P (inverseMap X) h = h → generated P h →
    ∀ a : A, P.pullClass P (inverseMap X) a = a → ∀ p : Polynomial ℝ,
    (∀ n : ℕ, p.eval (n:ℝ) = (chi P (n • h + a) : ℝ)) →
    p.eval 0 ≠ 0 → ∀ i : ℕ, i ≠ positiveRoots p → Subsingleton (sheafCohomology (P.rep a) i)

theorem translated_index (law : PairIndex X) (rr : ∀ a, chi P a ^ 2 = (degree (D.polar a).left : ℤ))
    (h : A) (am : ample (P.rep h)) (sym : P.pullClass P (inverseMap X) h = h) (gen : generated P h)
    (a : A) (p : Polynomial ℝ) (hp : ∀ n : ℕ, p.eval (n:ℝ) = (chi P (n • h + a) : ℝ))
    (nz : p.eval 0 ≠ 0) (i : ℕ) (ne : i ≠ positiveRoots p) :
    Subsingleton (sheafCohomology (P.rep a) i) := by
  have e := hp 0
  rw [Nat.cast_zero,zero_smul,zero_add] at e
  have ca : chi P a ≠ 0 := fun z => nz (by rw [e,z,Int.cast_zero])
  have dg : degree (D.polar a).left ≠ 0 := by
    intro z
    have q := rr a
    rw [z,Nat.cast_zero] at q
    exact ca (sq_eq_zero_iff.mp q)
  obtain ⟨_,_,sur,_⟩ := of_nonzero dg
  obtain ⟨b,f,fixed,_⟩ := symmetric_choice D a
  obtain ⟨v,hv⟩ := D.of_fixed b f
  obtain ⟨t,ht⟩ := lift_proper_point (D.polar a) v
  have eq : P.pullClass P (rightTranslate t).left a = a + b := by
    rw [← ht,D.polar_eval] at hv
    exact (sub_eq_iff_eq_add.mp hv).trans (add_comm _ _)
  have iso : IsIso (rightTranslate t) := by
    refine ⟨rightTranslate t⁻¹,?_,?_⟩
    · rw [← translate_mul,mul_inv_cancel,translate_one]
    · rw [← translate_mul,inv_mul_cancel,translate_one]
  have : IsIso (rightTranslate t).left := inferInstanceAs (IsIso ((Over.forget _).map (rightTranslate t)))
  apply trace_descent (rightTranslate t) (by rw [degree_iso]; exact odd_one) P P a i
  rw [eq]
  refine law.index P h am sym gen _ fixed p ?_ nz i ne
  intro n
  rw [hp,← add_assoc,add_comm _ b,chi_fixed D ⟨_,am⟩ _ b f]

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.translated_index
