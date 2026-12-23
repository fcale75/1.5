import ACSP.EulerPolynomialShift
import ACSP.ClassicalPolarization
import ACSP.DihedralGlobalDimension

namespace ACSP.Polarization.Euler
open AlgebraicGeometry CategoryTheory Filter
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem FiniteDegree
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
variable {k : Type} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [GrpObj Y] {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (P : PicardSystem X.left A) (Q : PicardSystem Y.left B)
    [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]

def chi (a : A) : ℤ := coherentEuler X.hom (numericalDimension X) (P.rep a)

def sections (a : A) : ℕ := Module.finrank k (Sections X.hom (P.rep a) ⊤)

def represents (h a : A) (p : Polynomial ℝ) : Prop :=
  ∀ n : ℕ, p.eval (n : ℝ) = (chi P (n • h + a) : ℝ)

theorem chi_sections (coh : ClassicalCohomology X) (a : A)
    (van : ∀ i : ℕ, i ≠ 0 → Subsingleton (sheafCohomology (P.rep a) i)) :
    chi P a = (sections P a : ℤ) := by
  unfold chi coherentEuler
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))]
  · rw [pow_zero,one_mul,sections,(FirstPull.sectionsEquiv X.hom (P.rep a)).finrank_eq]
    rfl
  · intro i _ ne
    have := coh.finite (P.rep a) (P.line a) i
    rw [(dimension_zero _ _ _).mpr (van i ne),Nat.cast_zero,mul_zero]

variable {P} {p : Polynomial ℝ} {h a : A}

/-- Shifting to the right of every real root makes the index zero. -/
theorem large_sections (coh : ClassicalCohomology X) (amp : ample (P.rep h))
    (rep : represents P h a p) (nz : p ≠ 0) :
    ∀ᶠ n : ℕ in atTop, p.eval (n:ℝ) = (sections P (n • h + a) : ℝ) := by
  filter_upwards [large_twist nz] with n hn
  have r : represents P h (n • h + a) (Polynomial.taylor (n:ℝ) p) := by
    intro t
    rw [Polynomial.taylor_eval,← Nat.cast_add,rep (t+n),add_smul,add_assoc]
  have nonzero : (Polynomial.taylor (n:ℝ) p).eval 0 ≠ 0 := by
    rw [Polynomial.taylor_eval,zero_add]
    exact hn.1
  have van := coh.index P h amp (n • h + a) _ r nonzero
  rw [hn.2] at van
  rw [rep n,chi_sections P coh _ van,Int.cast_natCast]

theorem large_nonnegative (coh : ClassicalCohomology X) (amp : ample (P.rep h))
    (rep : represents P h a p) : ∀ᶠ n : ℕ in atTop, 0 ≤ p.eval (n:ℝ) := by
  by_cases nz : p = 0
  · simp [nz]
  filter_upwards [large_sections coh amp rep nz] with n hn
  rw [hn]
  exact Nat.cast_nonneg _

end
end ACSP.Polarization.Euler
