import ACSP.NormDescent

/-!
# Adding a prime to the quaternion norm criterion

Two nonsquares have square product in the residue field. This
reduces the new triples to those with two equal entries, and
then to the four squares theorem.
-/
namespace ACSP.Hermitian.QuaternionModel.Descent
noncomputable section
variable {p : ℕ} {a b : ℤ}

theorem nonsquares [Fact p.Prime] {x y : ZMod p} (hx : ¬ IsSquare x) (hy : ¬ IsSquare y) :
    IsSquare (x*y) := by
  by_contra h
  have z := quadraticChar_neg_one_iff_not_isSquare.mpr h
  rw [map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr hx,
    quadraticChar_neg_one_iff_not_isSquare.mpr hy] at z
  norm_num at z

namespace Good
variable [Fact p.Prime] (ih : Good p)
include ih

theorem square_entry (ha : Small p a) (hb : Small p b) (sq : IsSquare (b : ZMod p)) :
    Represents a b p := by
  have small : Small p 1 := .inr ⟨by decide,by
    have := (Fact.out : p.Prime).two_le
    omega⟩
  have h := ih.residue hb small ha (by simpa using sq)
  rw [Int.cast_one,mul_one] at h
  exact h.exchange hb.ne

theorem minus (ha : Small p a) (ns : ¬ IsSquare (a : ZMod p)) :
    Represents a p (-1) := by
  have small : Small p (-1) := .inl rfl
  have nz : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  by_cases sq : IsSquare ((-1 : ℤ) : ZMod p)
  · simpa using (ih.square_entry ha small sq).exchange nz
  have r := ih.residue small ha small (nonsquares sq ns)
  simp only [Int.cast_neg, Int.cast_one] at r
  have u := (Represents.hamilton p (Nat.cast_nonneg _)).exchange nz
  exact (((r.cancel u (by norm_num)).exchange ha.ne).flip).exchange nz

theorem prime (ha : Small p a) (hb : Small p b) : Represents a b p := by
  by_cases sa : IsSquare (a : ZMod p)
  · exact (ih.square_entry hb ha sa).flip
  by_cases sb : IsSquare (b : ZMod p)
  · exact ih.square_entry ha hb sb
  have e := ih.residue ha hb ha (nonsquares sa sb)
  have r : Represents a p a := by
    simpa using (ih.minus ha sa).mul (Represents.neg_right p a).flip
  exact (e.cancel r ha.ne).exchange hb.ne

end Good

theorem Good.positive (ih : Good p) (hp : 0 < p) (ha : Small p a) (hb : Small p b) :
    Represents a b p := by
  by_cases h : p = 1
  · rw [h,Nat.cast_one]
    exact Represents.one _ _
  by_cases pr : p.Prime
  · have : Fact p.Prime := ⟨pr⟩
    exact ih.prime ha hb
  obtain ⟨m,⟨n,e⟩,nm,ne⟩ := Nat.exists_dvd_of_not_prime (by omega) pr
  have pm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at e; omega)
  have pn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at e; omega)
  have lm : m < p := lt_of_le_of_ne (Nat.le_of_dvd hp ⟨n,e⟩) ne
  have ln : n < p := by nlinarith [show 2 ≤ m by omega]
  have atom (x : ℕ) (pos : 0 < x) (lt : x < p) : Represents a b x := by
    have u : Small p x := .inr ⟨by exact_mod_cast pos,by exact_mod_cast lt⟩
    simpa using ih a b x ha hb u (.inr (.inr (by exact_mod_cast pos)))
  rw [e,Nat.cast_mul]
  exact (atom m pm lm).mul (atom n pn ln)

end
end ACSP.Hermitian.QuaternionModel.Descent
