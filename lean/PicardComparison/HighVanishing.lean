import ACSP.AmpleInputs
import TraceDescent

/-! # Eventual vanishing on the source and on an odd quotient -/
namespace ACSP.Polarization.Euler
open AlgebraicGeometry CategoryTheory Filter Polynomial
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem FiniteDegree
noncomputable section
set_option maxHeartbeats 2200000
variable {k : Type} [Field k] [IsAlgClosed k] [CharP k 2]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (P : PicardSystem X.left A) (Q : PicardSystem Y.left B)

def high_vanishing {Z : Scheme.{0}} {C : Type} [AddCommGroup C]
    (R : PicardSystem Z C) (a : C) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, i ≠ 0 → Subsingleton (sheafCohomology (R.rep (n • a)) i)

theorem source_vanishing (cx : ClassicalCohomology X) (a : A) (amp : ample (P.rep a))
    (hn : chi P a ≠ 0) : high_vanishing P a := by
  obtain ⟨p,hp⟩ := cx.polynomial P a amp 0
  have nz : p ≠ 0 := by
    intro z
    have h := hp 1
    rw [z,eval_zero,one_smul,add_zero] at h
    exact hn (Int.cast_eq_zero.mp h.symm)
  filter_upwards [large_twist nz] with n en
  have t : (taylor (n:ℝ) p).eval 0 ≠ 0 := by
    rw [taylor_eval,zero_add]
    exact en.1
  rw [← en.2]
  apply cx.index P a amp _ _ _ t
  intro m
  rw [taylor_eval,← Nat.cast_add,hp,add_smul,add_zero]

omit [GrpObj X] [GrpObj Y] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    [IsAlgClosed k] in
theorem image_vanishing (f : X ⟶ Y) [IsFinite f.left] [Etale f.left] [Surjective f.left]
    (odd : Odd (degree f.left)) (b : B)
    (h : high_vanishing P (Q.pullClass P f.left b)) : high_vanishing Q b := by
  filter_upwards [h] with n en
  intro i hi
  apply trace_descent f odd P Q
  rw [map_nsmul]
  exact en i hi

omit [CharP k 2] [IsAlgClosed k] [GrpObj X] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left] in
theorem high_sections (fin : lineFinite X) (a : A) (van : high_vanishing P a) :
    ∀ᶠ n : ℕ in atTop, chi P (n • a) = (sections P (n • a) : ℤ) := by
  filter_upwards [van] with n hn
  unfold chi coherentEuler
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))]
  · rw [pow_zero,one_mul,sections,(FirstPull.sectionsEquiv X.hom (P.rep _)).finrank_eq]
    rfl
  · intro i _ ne
    have := fin (P.rep (n • a)) (P.line _) i
    rw [(dimension_zero _ _ _).mpr (hn i ne),Nat.cast_zero,mul_zero]

end
end ACSP.Polarization.Euler
#print axioms ACSP.Polarization.Euler.image_vanishing
