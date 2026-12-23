import HighVanishing
import ShiftedMonomials
import ACSP.EulerSectionBounds

/-! # Recovering the coefficient from the section estimates -/
namespace ACSP.Polarization.Euler
open AlgebraicGeometry CategoryTheory Filter
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem FiniteDegree
noncomputable section
set_option maxHeartbeats 1800000
variable {k : Type} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (P : PicardSystem X.left A) (Q : PicardSystem Y.left B)

theorem monomial_scale (fx : lineFinite X) (fy : lineFinite Y)
    (a : A) (b : B) (d : ℕ) (bounds : sectionBounds P Q a b d)
    (nz : chi P a ≠ 0) (up : high_vanishing P a) (down : high_vanishing Q b)
    {r s : ℕ} (hr : ∀ n : ℕ, chi P (n • a) = chi P a * (n:ℤ)^r)
    (hs : ∀ n : ℕ, chi Q (n • b) = chi Q b * (n:ℤ)^s) :
    chi P a = (d:ℤ) * chi Q b ∧ r = s := by
  have pu := high_sections P fx a up
  have qv := high_sections Q fy b down
  have pos : 0 < chi P a := by
    obtain ⟨n,hn,big⟩ := (pu.and (eventually_ge_atTop 1)).exists
    rw [hr] at hn
    have p : 0 ≤ chi P a * (n:ℤ)^r := hn.symm ▸ Int.natCast_nonneg _
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left p (by positivity)) nz.symm
  have non : 0 ≤ chi Q b := by
    obtain ⟨n,hn,big⟩ := (qv.and (eventually_ge_atTop 1)).exists
    rw [hs] at hn
    apply nonneg_of_mul_nonneg_left (b := (n:ℤ)^s)
    · rw [hn]; positivity
    · positivity
  obtain ⟨l,m,lo,hi⟩ := bounds
  apply shifted_monomials (r := r) (s := s) m l pos (by positivity)
  · filter_upwards [pu,(tendsto_add_atTop_nat m).eventually qv] with n u v
    rw [← hr,mul_assoc,← hs,u,v]
    exact_mod_cast hi n
  · filter_upwards [qv,(tendsto_add_atTop_nat l).eventually pu] with n u v
    rw [← hr,mul_assoc,← hs,u,v]
    exact_mod_cast lo n

end
end ACSP.Polarization.Euler
#print axioms ACSP.Polarization.Euler.monomial_scale
