import ACSP.TernaryRadical

/-! # An index two enlargement without any local splitting hypothesis -/
namespace ACSP.Ternary
open Matrix
noncomputable section

variable {B : Mat ℤ}

theorem q_add (sym : Bᵀ = B) (x y : Vec ℤ) :
    q B (x+y) = q B x + q B y + 2*(x ⬝ᵥ (B *ᵥ y)) := by
  have eq : y ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ (B *ᵥ y) := by
    rw [dotProduct_mulVec,← vecMul_transpose B y,sym,dotProduct_comm]
  unfold q
  rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,eq]
  ring

/-- Modulo two the norm is a linear form. Pick two independent vectors
in its kernel according to the parities of the three diagonal entries. -/
theorem two_vectors (sym : Bᵀ = B) :
    ∃ x y, Primitive 2 x ∧ Primitive 2 y ∧ Primitive 2 (x+y) ∧
      (2:ℤ) ∣ q B x ∧ (2:ℤ) ∣ q B y := by
  have e : B 1 0 = B 0 1 := congrArg (fun M => M 0 1) sym
  have f : B 2 0 = B 0 2 := congrArg (fun M => M 0 2) sym
  have g : B 2 1 = B 1 2 := congrArg (fun M => M 1 2) sym
  by_cases a : (2:ℤ) ∣ B 0 0 <;> by_cases b : (2:ℤ) ∣ B 1 1
  · refine ⟨![1,0,0],![0,1,0],⟨0,by decide⟩,⟨1,by decide⟩,⟨0,by decide⟩,?_⟩
    simp [q,mulVec,dotProduct,Fin.sum_univ_three,a,b]
  all_goals by_cases c : (2:ℤ) ∣ B 2 2
  · refine ⟨![1,0,0],![0,0,1],⟨0,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩,?_⟩
    simp [q,mulVec,dotProduct,Fin.sum_univ_three,a,c]
  · refine ⟨![1,0,0],![0,1,1],⟨0,by decide⟩,⟨1,by decide⟩,⟨0,by decide⟩,?_⟩
    simp [q,mulVec,dotProduct,Fin.sum_univ_three,a,g]
    omega
  · refine ⟨![0,1,0],![0,0,1],⟨1,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩,?_⟩
    simp [q,mulVec,dotProduct,Fin.sum_univ_three,b,c]
  · refine ⟨![0,1,0],![1,0,1],⟨1,by decide⟩,⟨0,by decide⟩,⟨1,by decide⟩,?_⟩
    simp [q,mulVec,dotProduct,Fin.sum_univ_three,b,f]
    omega
  · refine ⟨![0,0,1],![1,1,0],⟨2,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,?_⟩
    simp [q,mulVec,dotProduct,Fin.sum_univ_three,c,e]
    omega
  · refine ⟨![1,1,0],![1,0,1],⟨1,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩,?_⟩
    simp [q,mulVec,dotProduct,Fin.sum_univ_three,e,f]
    omega

theorem at_two (sym : Bᵀ = B) (minors : ∀ i j, (2:ℤ) ∣ B.adjugate i j) :
    Enlargeable B 2 := by
  obtain ⟨x,y,px,py,ps,hx,hy⟩ := two_vectors sym
  have rad := radical_of_minors Nat.prime_two sym (by simpa using minors)
  have rx := rad x (by simpa using hx)
  have ry := rad y (by simpa using hy)
  by_cases a : 4 ∣ q B x
  · exact ⟨x,px,rx,by simpa using a⟩
  by_cases b : 4 ∣ q B y
  · exact ⟨y,py,ry,by simpa using b⟩
  have even : (2:ℤ) ∣ x ⬝ᵥ (B *ᵥ y) := by simpa using dvd_dot x ry
  have sq : (4:ℤ) ∣ q B (x+y) := by rw [q_add sym]; omega
  exact ⟨x+y,ps,rad _ (by norm_num; omega),by simpa using sq⟩

theorem enlargeable {p : ℕ} (hp : p.Prime) (sym : Bᵀ = B)
    (det : (p:ℤ)^2 ∣ B.det)
    (iso : p ≠ 2 → ∃ x, Primitive p x ∧ (p:ℤ)^2 ∣ q B x) : Enlargeable B p := by
  by_cases m : ∀ i j, (p:ℤ) ∣ B.adjugate i j
  · by_cases two : p = 2
    · subst p
      exact at_two sym (by simpa using m)
    obtain ⟨x,pr,h⟩ := iso two
    exact ⟨x,pr,radical_of_minors hp sym m x
      (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) h),h⟩
  push Not at m
  obtain ⟨i,j,h⟩ := m
  exact adjugate_column det i j h

end
end ACSP.Ternary
