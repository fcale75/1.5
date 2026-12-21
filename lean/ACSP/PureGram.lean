import ACSP.TernaryIsotropic

/-! # An orthonormal basis for the pure rational quaternion norm -/
namespace ACSP.Ternary
open Matrix
noncomputable section

open Hermitian.QuaternionModel

def pureGram {R : Type} [CommRing R] (a b : R) : Mat R :=
  !![-a,0,0;0,-b,0;0,0,a*b]

theorem pure_det (a b : ℚ) : (pureGram a b).det = (a*b)^2 := by
  simp [pureGram,det_fin_three]
  ring

theorem pure_sym (a b : ℚ) : (pureGram a b)ᵀ = pureGram a b := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem pure_q {R : Type} [CommRing R] (a b : R) (x : Vec R) :
    q (pureGram a b) x = -a*(x 0)^2 - b*(x 1)^2 + a*b*(x 2)^2 := by
  simp [pureGram,q,dotProduct,mulVec,Fin.sum_univ_three]
  ring

theorem pure_positive {a b : ℚ} (ha : a < 0) (hb : b < 0) :
    Positive (pureGram a b) := by
  intro x nx
  rw [pure_q,sub_eq_add_neg,← neg_mul]
  have na := neg_pos.mpr ha
  have nb := neg_pos.mpr hb
  have nab := mul_pos_of_neg_of_neg ha hb
  by_cases z : x 0 = 0
  · by_cases w : x 1 = 0
    · have t : x 2 ≠ 0 := by
        intro bad
        apply nx
        ext i
        fin_cases i <;> simp [z,w,bad]
      positivity
    positivity
  positivity

theorem pure_integral (a b : ℚ) : ∃ B, Realizes (pureGram a b) B := by
  let P : Mat ℚ := !![(a.den:ℚ),0,0;0,b.den,0;0,0,(a.den:ℚ)*b.den]
  have da : (a.den:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_ne_zero
  have db : (b.den:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_ne_zero
  refine ⟨pureGram (a.num*(a.den:ℤ)) (b.num*(b.den:ℤ)),P,?_,?_⟩
  · simp [P,det_fin_three,da,db]
  · have eq (m n : ℤ) : castMat ℚ (pureGram m n) = pureGram (m:ℚ) (n:ℚ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [castMat,pureGram]
    rw [eq,clear_square a,clear_square b]
    unfold P
    generalize (a.den:ℚ) = d at *
    generalize (b.den:ℚ) = e at *
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pureGram,Matrix.mul_apply,Fin.sum_univ_three] <;> ring

/-- The norm equation u² − a v² = b gives a pure quaternion of norm zero
with coordinates (b, a v, u). -/
theorem pure_zero {K : Type} [Field K] {a b : ℚ} (f : ℚ →+* K)
    (hb : b ≠ 0) (u v : K) (e : u^2 - f a*v^2 = f b) :
    Isotropic (f.mapMatrix (pureGram a b)) := by
  have eq : f.mapMatrix (pureGram a b) = pureGram (f a) (f b) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pureGram]
    simpa using map_mul f a b
  rw [eq]
  refine ⟨![f b,f a*v,u],fun h => (map_ne_zero_iff f f.injective).mpr hb (congrFun h 0),?_⟩
  rw [pure_q]
  change - f a * (f b)^2 - f b * (f a * v)^2 + f a * f b * u^2 = 0
  linear_combination (f a * f b) * e

theorem pure_basis {a b : ℚ} (ha : a < 0) (hb : b < 0)
    (split : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ∃ u v : ℚ_[p], u^2 - (a:ℚ_[p])*v^2 = (b:ℚ_[p])) :
    ∃ P : Mat ℚ, P.det ≠ 0 ∧ Pᵀ * pureGram a b * P = 1 := by
  apply descent (pure_sym a b) (pure_positive ha hb) _ _ (pure_integral a b)
  · intro B h p hp odd _
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨u,v,e⟩ := split p odd
    exact primitive_zero (h.isotropic _ (pure_zero (Rat.castHom ℚ_[p]) hb.ne u v e))
  · rw [pure_det]
    exact sq_pos_of_ne_zero (mul_ne_zero ha.ne hb.ne)
  · rw [pure_det,sq]
    exact ⟨_,rfl⟩

end
end ACSP.Ternary
