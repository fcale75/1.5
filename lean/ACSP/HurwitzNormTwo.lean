import ACSP.HurwitzNormOne

/-!
# Every element of norm two is a left unit multiple of 1+i
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

set_option maxHeartbeats 2000000 in
theorem eight_squares : ∀ a b c d : Fin 5,
    small a ^ 2 + small b ^ 2 + small c ^ 2 + small d ^ 2 = 8 →
    ∃ x : Bool × Fin 12, signed x * (1+i) = halves (small a) (small b) (small c) (small d) := by
  decide +kernel

theorem small_of_sq_eight {a : ℤ} (h : a^2 ≤ 8) : ∃ x, small x = a := by
  have l : -2 ≤ a := by
    by_contra! e
    have : a ≤ -3 := by omega
    nlinarith
  have u : a ≤ 2 := by
    by_contra! e
    have : 3 ≤ a := by omega
    nlinarith
  refine ⟨⟨(a+2).toNat,by omega⟩,?_⟩
  simp only [small]
  omega

theorem double_of_norm {x : Q} (hx : x ∈ order) (h : normSq x = 2) :
    ∃ t, signed t * (1+i) = x := by
  obtain ⟨a,b,c,d,rfl⟩ := hx
  have eq : coord a b c d = halves (2*a+d) (2*b+d) (2*c+d) d := by
    apply Quaternion.ext <;> simp [coord,halves] <;> ring
  rw [eq,normSq_def'] at h
  rw [eq]
  generalize 2*a+d = A, 2*b+d = B, 2*c+d = C at h ⊢
  have len : A^2+B^2+C^2+d^2 = 8 := by
    simp only [halves] at h
    have e : (A:ℚ)^2+(B:ℚ)^2+(C:ℚ)^2+(d:ℚ)^2 = 8 := by linarith
    exact_mod_cast e
  obtain ⟨u,hu⟩ := small_of_sq_eight (a := A) (by nlinarith [sq_nonneg B,sq_nonneg C,sq_nonneg d])
  obtain ⟨v,hv⟩ := small_of_sq_eight (a := B) (by nlinarith [sq_nonneg A,sq_nonneg C,sq_nonneg d])
  obtain ⟨w,hw⟩ := small_of_sq_eight (a := C) (by nlinarith [sq_nonneg A,sq_nonneg B,sq_nonneg d])
  obtain ⟨s,hs⟩ := small_of_sq_eight (a := d) (by nlinarith [sq_nonneg A,sq_nonneg B,sq_nonneg C])
  rw [← hu,← hv,← hw,← hs] at len ⊢
  exact eight_squares u v w s len


end
end ACSP.Hurwitz.Arithmetic
