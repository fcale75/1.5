import ACSP.ResiduePolynomial

/-! # A nonsplit quadratic extension of a finite completion misses a nonzero norm -/
namespace ACSP.LocalQuaternion
open ACSP.Hermitian Module
noncomputable section

open IsUltrametricDist
section
variable {L : Type} [NormedField L]

private theorem even_zero : SquareSize (0 : L) := ⟨0,by simp⟩

private theorem even_binary {d : L} (h : ∀ x : L, SquareSize (x^2-d)) (r s : L) :
    SquareSize (r^2-d*s^2) := by
  by_cases z : s = 0
  · exact ⟨r,by simp [z,norm_pow]⟩
  obtain ⟨k,e⟩ := h (r/s)
  refine ⟨k*s,?_⟩
  rw [show r^2-d*s^2 = ((r/s)^2-d)*s^2 by
    rw [sub_mul,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ z)],norm_mul,e,norm_pow,
    norm_mul,mul_pow]

private theorem discriminant [CharZero L] {z : L}
    (good : ∀ t : L, t^2-t+z ≠ 0 ∧ SquareSize (t^2-t+z)) (x : L) :
    x^2-(1-4*z) ≠ 0 ∧ SquareSize (x^2-(1-4*z)) := by
  let t := (x+1)/2
  obtain ⟨ne,k,e⟩ := good t
  rw [show x^2-(1-4*z) = 2^2*(t^2-t+z) by unfold t; ring]
  exact ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) ne,2*k,by
    rw [norm_mul,norm_pow,e,norm_mul,mul_pow]⟩

/-- If r² - a s² = -d e and a = d b² + e, then
r² - d (b s)² = e (s² - d). Both binary values have even valuation. -/
private theorem transfer {a b d e : L} (eq : a = d*b^2+e)
    (good : ∀ x : L, x^2-d ≠ 0 ∧ SquareSize (x^2-d)) (odd : ¬ SquareSize e) :
    ∃ t : L, t ≠ 0 ∧ ¬ ∃ r s : L, r^2-a*s^2 = t := by
  have nd : d ≠ 0 := by simpa using (good 0).1
  have ne : e ≠ 0 := fun z => odd (z.symm ▸ even_zero)
  refine ⟨-d*e,mul_ne_zero (neg_ne_zero.mpr nd) ne,?_⟩
  rintro ⟨r,s,h⟩
  have iden : r^2-d*(b*s)^2 = e*(s^2-d) := by
    rw [eq] at h
    linear_combination h
  obtain ⟨l,hl⟩ := even_binary (fun x => (good x).2) r (b*s)
  obtain ⟨nz,k,hk⟩ := good s
  apply odd
  refine ⟨l/k,?_⟩
  rw [norm_div,div_pow,← hl,← hk,iden,norm_mul,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr nz)]

variable [CompleteSpace L] [IsUltrametricDist L]

private theorem perturb {a b z : L} (ns : ¬IsSquare a) (odd : ¬ SquareSize (b^2-a))
    (bound : ‖z‖ ≤ 1) : ¬ SquareSize (a-(1-4*z)*b^2) := by
  have lt : ‖2*b‖^2 < ‖b^2-a‖ := by
    rcases lt_trichotomy (‖2*b‖^2) ‖b^2-a‖ with h|h|h
    · exact h
    · exact (odd ⟨2*b,h.symm⟩).elim
    obtain ⟨x,hx⟩ := OddDivision.large_trace h
    exfalso
    apply ns
    exact (isSquare_iff_exists_sq _).mpr ⟨b-x,by linear_combination hx⟩
  have h : ‖(2*b)^2*z‖ < ‖a-b^2‖ := by
    rw [norm_sub_rev,norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (sq_nonneg _) bound).trans_lt lt
  rintro ⟨k,hk⟩
  rw [show a-(1-4*z)*b^2 = (a-b^2)+(2*b)^2*z by ring,
    norm_add_eq_max_of_norm_ne_norm h.ne',max_eq_left h.le,norm_sub_rev] at hk
  exact odd ⟨k,hk⟩

end

open NumberField IsDedekindDomain HeightOneSpectrum
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "O" => v.adicCompletionIntegers F

/-- This includes the places above two. -/
theorem missing_norm {a : K} (ns : ¬ IsSquare a) :
    ∃ t : K, t ≠ 0 ∧ ¬ ∃ r s : K, r^2-a*s^2 = t := by
  by_cases all : ∀ b : K, SquareSize (b^2-a)
  · obtain ⟨π,hπ⟩ := odd_size v
    refine ⟨π,fun z => hπ (z.symm ▸ even_zero),?_⟩
    rintro ⟨r,s,rfl⟩
    exact hπ (even_binary all r s)
  push Not at all
  obtain ⟨b,odd⟩ := all
  obtain ⟨z,bound,good⟩ := residue_polynomial v
  exact transfer (b := b) (by ring) (discriminant good) (perturb ns odd bound)

end
end ACSP.LocalQuaternion

