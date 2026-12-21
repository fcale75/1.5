import ACSP.TernaryLattice

/-! # Descent on the determinant of an integral ternary lattice -/
namespace ACSP.Ternary
open Matrix
noncomputable section

variable {A : Mat ℚ} {B : Mat ℤ} {p : ℕ}

theorem Realizes.smaller (h : Realizes A B) (sym : Aᵀ = A) (pos : 0 < A.det)
    (hp : p.Prime) (en : Enlargeable B p) : ∃ C, Realizes A C ∧ C.det < B.det := by
  obtain ⟨U,C,det,e⟩ := index_p hp (h.symm sym) en
  have pn : (1:ℚ) < p := by exact_mod_cast hp.one_lt
  have n : U.det ≠ 0 := det.symm ▸ inv_ne_zero (by linarith : (p:ℚ) ≠ 0)
  have small : U.det ^ 2 < 1 := by
    rw [det,inv_pow]
    exact inv_lt_one_of_one_lt₀ (by nlinarith)
  have posB : (0:ℚ) < B.det := by exact_mod_cast h.det_pos pos
  refine ⟨C,h.change n e,?_⟩
  have le : (C.det:ℚ) < B.det := by
    rw [← cast_det,← e,det_mul,det_mul,det_transpose,cast_det,mul_right_comm,← sq]
    exact mul_lt_of_lt_one_left posB small
  exact_mod_cast le

/-- The only local information used is a primitive zero modulo p² at
each odd prime dividing the determinant of a chosen integral lattice. -/
theorem descent (sym : Aᵀ = A) (pos : Positive A) (pd : 0 < A.det)
    (sq : IsSquare A.det) (start : ∃ B, Realizes A B)
    (localZero : ∀ B, Realizes A B → ∀ p : ℕ, p.Prime → p ≠ 2 → (p:ℤ) ∣ B.det →
      ∃ x, Primitive p x ∧ (p:ℤ)^2 ∣ q B x) :
    ∃ P : Mat ℚ, P.det ≠ 0 ∧ Pᵀ * A * P = 1 := by
  obtain ⟨B,h,minimal⟩ := least _ start (fun B => B.det) (fun _ h => (h.det_pos pd).le)
  have one : B.det = 1 := by
    by_contra ne
    have nn : B.det.natAbs ≠ 1 := by
      have := h.det_pos pd
      omega
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd nn
    have div := Int.natCast_dvd.mpr hd
    have div₂ : (p:ℤ)^2 ∣ B.det := by
      obtain ⟨d,eq⟩ := h.square sq
      rw [eq] at div ⊢
      have mul := Nat.prime_iff_prime_int.mp hp
      have k : (p:ℤ) ∣ d := or_self_iff.mp (mul.dvd_or_dvd div)
      rw [pow_two]
      exact mul_dvd_mul k k
    have en := enlargeable hp (h.symm sym) div₂ (fun hn => localZero B h p hp hn div)
    obtain ⟨C,hc,lt⟩ := h.smaller sym pd hp en
    exact lt.not_ge (minimal C hc)
  obtain ⟨P,nz,e⟩ := h.one (unimodular (h.positive pos) (h.symm sym) one)
  exact ⟨P,nz,e.trans (map_one (Int.castRingHom ℚ).mapMatrix)⟩

end
end ACSP.Ternary
