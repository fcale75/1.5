import ACSP.TernaryUnimodular

/-! # Finding a vector in the radical from the minors -/
namespace ACSP.Ternary
open Matrix
noncomputable section

variable {B : Mat ℤ} {p : ℕ}

def Primitive (p : ℕ) (x : Vec ℤ) : Prop := ∃ i, ¬ (p:ℤ) ∣ x i
def Radical (B : Mat ℤ) (p : ℕ) (x : Vec ℤ) : Prop := ∀ i, (p:ℤ) ∣ (B *ᵥ x) i

def Enlargeable (B : Mat ℤ) (p : ℕ) : Prop :=
  ∃ x, Primitive p x ∧ Radical B p x ∧ (p:ℤ)^2 ∣ q B x

theorem dvd_dot {d : ℤ} {y : Vec ℤ} (x : Vec ℤ) (h : ∀ i, d ∣ y i) : d ∣ x ⬝ᵥ y :=
  Finset.dvd_sum (fun i _ => dvd_mul_of_dvd_right (h i) _)

theorem adjugate_column (det : (p:ℤ)^2 ∣ B.det) (i j : Fin 3)
    (nz : ¬ (p:ℤ) ∣ B.adjugate i j) : Enlargeable B p := by
  let x : Vec ℤ := fun k => B.adjugate k j
  have h (k : Fin 3) : (p:ℤ)^2 ∣ (B *ᵥ x) k := by
    change (p:ℤ)^2 ∣ (B * B.adjugate) k j
    rw [mul_adjugate,Matrix.smul_apply,smul_eq_mul]
    exact dvd_mul_of_dvd_left det _
  exact ⟨x,⟨i,nz⟩,fun k => dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) (h k),
    dvd_dot x h⟩

/-- Lagrange's identity with the second vector a coordinate vector. -/
theorem minor_identity (sym : Bᵀ = B) (x : Vec ℤ) (i : Fin 3) :
    ∃ y, B i i * q B x - ((B *ᵥ x) i)^2 = q B.adjugate y := by
  have e : B 1 0 = B 0 1 := congrArg (fun M => M 0 1) sym
  have f : B 2 0 = B 0 2 := congrArg (fun M => M 0 2) sym
  have g : B 2 1 = B 1 2 := congrArg (fun M => M 1 2) sym
  fin_cases i
  · refine ⟨![0, -x 2, x 1], ?_⟩
    simp [q,mulVec,dotProduct,Fin.sum_univ_three,adjugate_fin_three,e,f,g]
    ring
  · refine ⟨![x 2, 0, -x 0], ?_⟩
    simp [q,mulVec,dotProduct,Fin.sum_univ_three,adjugate_fin_three,e,f,g]
    ring
  · refine ⟨![-x 1, x 0, 0], ?_⟩
    simp [q,mulVec,dotProduct,Fin.sum_univ_three,adjugate_fin_three,e,f,g]
    ring

/-- If all the two by two minors vanish modulo p, every isotropic
vector modulo p belongs to the radical, including in characteristic two. -/
theorem radical_of_minors (hp : p.Prime) (sym : Bᵀ = B)
    (minors : ∀ i j, (p:ℤ) ∣ B.adjugate i j) (x : Vec ℤ)
    (hx : (p:ℤ) ∣ q B x) : Radical B p x := by
  intro i
  obtain ⟨y,hy⟩ := minor_identity sym x i
  have hd : (p:ℤ) ∣ q B.adjugate y := by
    apply dvd_dot
    intro j
    rw [mulVec,dotProduct_comm]
    exact dvd_dot _ (minors j)
  apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n := 2)
  rw [← sub_sub_cancel (B i i * q B x) (((B *ᵥ x) i)^2),hy]
  exact dvd_sub (dvd_mul_of_dvd_right hx _) hd

end
end ACSP.Ternary
