import ACSP.TernaryDeterminant

/-! # Choosing a basis of least total norm -/
namespace ACSP.Ternary
open Matrix
noncomputable section

abbrev Mat (R : Type) := Matrix (Fin 3) (Fin 3) R
abbrev Vec (R : Type) := Fin 3 → R

def q {R : Type} [CommRing R] (A : Mat R) (x : Vec R) := x ⬝ᵥ (A *ᵥ x)

def Positive {R : Type} [CommRing R] [LT R] (A : Mat R) : Prop :=
  ∀ x : Vec R, x ≠ 0 → 0 < q A x

theorem least {α : Type} (p : α → Prop) (h : ∃ x, p x) (f : α → ℤ)
    (pos : ∀ x, p x → 0 ≤ f x) : ∃ x, p x ∧ ∀ y, p y → f x ≤ f y := by
  classical
  have ex : ∃ n : ℕ, ∃ x, p x ∧ (f x).toNat = n := by
    obtain ⟨x,hx⟩ := h
    exact ⟨_,x,hx,rfl⟩
  obtain ⟨x,hx,eq⟩ := Nat.find_spec ex
  refine ⟨x,hx,fun y hy => ?_⟩
  have le := Nat.find_min' ex (show ∃ z, p z ∧ (f z).toNat = (f y).toNat from ⟨y,hy,rfl⟩)
  have := pos y hy
  omega

def weight (A : Mat ℤ) := A 0 0 + A 1 1 + A 2 2

def Same (A B : Mat ℤ) : Prop := ∃ P : Mat ℤ, P.det ^ 2 = 1 ∧ Pᵀ * A * P = B

variable {A B : Mat ℤ}

theorem Same.comp (h : Same A B) (P : Mat ℤ) (hp : P.det ^ 2 = 1) :
    Same A (Pᵀ * B * P) := by
  obtain ⟨Q,hq,rfl⟩ := h
  exact ⟨Q * P,by rw [det_mul,mul_pow,hp,hq,one_mul],by simp [Matrix.mul_assoc]⟩

theorem Same.diag (h : Same A B) (ha : Positive A) (i : Fin 3) : 0 < B i i := by
  obtain ⟨P,hp,rfl⟩ := h
  rw [Matrix.mul_assoc]
  apply ha (fun j => P j i)
  intro bad
  have z := det_eq_zero_of_column_eq_zero (A := P) i (fun j => congrFun bad j)
  simp [z] at hp

theorem Same.symm (h : Same A B) (ha : Aᵀ = A) : Bᵀ = B := by
  obtain ⟨P,_,rfl⟩ := h
  simp [ha,Matrix.mul_assoc]

theorem Same.det (h : Same A B) : B.det = A.det := by
  obtain ⟨P,hp,rfl⟩ := h
  rw [det_mul,det_mul,det_transpose,mul_right_comm,← sq,hp,one_mul]

structure Minimal (B : Mat ℤ) : Prop where
  sorted₁ : B 0 0 ≤ B 1 1
  sorted₂ : B 1 1 ≤ B 2 2
  change : ∀ P : Mat ℤ, P.det ^ 2 = 1 → weight B ≤ weight (Pᵀ * B * P)

/-- Minimize the sum of the three norms, breaking ties by minimizing the first
and then the second norm. Thus the three norms are in increasing order. -/
theorem minimize (ha : Positive A) : ∃ B, Same A B ∧ Minimal B := by
  have ex : ∃ B, Same A B := ⟨A,1,by simp,by simp⟩
  have low (B) (h : Same A B) : 0 ≤ weight B :=
    add_nonneg (add_nonneg (h.diag ha 0).le (h.diag ha 1).le) (h.diag ha 2).le
  let T := fun B => Same A B ∧ ∀ C, Same A C → weight B ≤ weight C
  have exT : ∃ B, T B := least _ ex _ low
  let S := fun B => T B ∧ ∀ C, T C → B 0 0 ≤ C 0 0
  have exS : ∃ B, S B := least T exT (fun B => B 0 0) (fun B h => (h.1.diag ha 0).le)
  obtain ⟨B,hB,hb⟩ := least S exS (fun B => B 1 1) (fun B h => (h.1.1.diag ha 1).le)
  have ht (P : Mat ℤ) (hp : P.det ^ 2 = 1) (he : weight (Pᵀ * B * P) = weight B) :
      T (Pᵀ * B * P) := ⟨hB.1.1.comp P hp,fun C hc => he.le.trans (hB.1.2 C hc)⟩
  refine ⟨B,hB.1.1,?_,?_,fun P hp => hB.1.2 _ (hB.1.1.comp P hp)⟩
  · let P : Mat ℤ := !![0,1,0;1,0,0;0,0,1]
    have h := ht P (by simp [P,det_fin_three]) (by
      simp [P,weight,Matrix.mul_apply,Fin.sum_univ_three]
      ring)
    simpa [P,Matrix.mul_apply,Fin.sum_univ_three] using hB.2 _ h
  · let P : Mat ℤ := !![1,0,0;0,0,1;0,1,0]
    have h := ht P (by simp [P,det_fin_three]) (by
      simp [P,weight,Matrix.mul_apply,Fin.sum_univ_three]
      ring)
    have k : S (Pᵀ * B * P) := ⟨h,fun C hc => by
      simpa [P,Matrix.mul_apply,Fin.sum_univ_three] using hB.2 C hc⟩
    simpa [P,Matrix.mul_apply,Fin.sum_univ_three] using hb _ k

end
end ACSP.Ternary
