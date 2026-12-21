import ACSP.TernaryMinimum

/-! # The integral orthonormal basis in rank three -/
namespace ACSP.Ternary
open Matrix
noncomputable section

variable {B : Mat ℤ}

theorem Minimal.shear₂ (m : Minimal B) (sym : Bᵀ = B) (i : ℤ) :
    0 ≤ B 0 0*i^2 + 2*i*B 0 1 := by
  have h := m.change !![1,i,0;0,1,0;0,0,1] (by simp [det_fin_three])
  have e : B 1 0 = B 0 1 := congrArg (fun M => M 0 1) sym
  simp [weight,Matrix.mul_apply,Fin.sum_univ_three,e] at h
  linarith

theorem Minimal.shear₃ (m : Minimal B) (sym : Bᵀ = B) (i j : ℤ) :
    0 ≤ B 0 0*i^2 + B 1 1*j^2 + 2*(i*j*B 0 1 + i*B 0 2 + j*B 1 2) := by
  have h := m.change !![1,0,i;0,1,j;0,0,1] (by simp [det_fin_three])
  have e : B 1 0 = B 0 1 := congrArg (fun M => M 0 1) sym
  have f : B 2 0 = B 0 2 := congrArg (fun M => M 0 2) sym
  have g : B 2 1 = B 1 2 := congrArg (fun M => M 1 2) sym
  simp [weight,Matrix.mul_apply,Fin.sum_univ_three,e,f,g] at h
  linarith

theorem Minimal.identity (m : Minimal B) (sym : Bᵀ = B)
    (pos : 0 < B 0 0) (det : B.det = 1) : B = 1 := by
  have e : B 1 0 = B 0 1 := congrArg (fun M => M 0 1) sym
  have f : B 2 0 = B 0 2 := congrArg (fun M => M 0 2) sym
  have g : B 2 1 = B 1 2 := congrArg (fun M => M 1 2) sym
  rw [det_fin_three,e,f,g] at det
  have r : 2*|B 0 1| ≤ B 0 0 := by
    have h := m.shear₂ sym 1
    have k := m.shear₂ sym (-1)
    norm_num at h k
    rw [abs_eq_max_neg]
    omega
  have s : 2*|B 0 2| ≤ B 0 0 := by
    have h := m.shear₃ sym 1 0
    have k := m.shear₃ sym (-1) 0
    norm_num at h k
    rw [abs_eq_max_neg]
    omega
  have t : 2*|B 1 2| ≤ B 1 1 := by
    have h := m.shear₃ sym 0 1
    have k := m.shear₃ sym 0 (-1)
    norm_num at h k
    rw [abs_eq_max_neg]
    omega
  obtain ⟨a,b,c,u,v,w⟩ := reduced_one pos m.sorted₁ m.sorted₂ r s t
    (m.shear₃ sym) (by linarith)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e,f,g,a,b,c,u,v,w]

/-- Every positive integral symmetric ternary form of determinant one
admits an integral orthonormal basis. -/
theorem unimodular (pos : Positive B) (sym : Bᵀ = B) (det : B.det = 1) :
    Same B 1 := by
  obtain ⟨C,h,m⟩ := minimize pos
  exact m.identity (h.symm sym) (h.diag pos 0) (h.det.trans det) ▸ h

end
end ACSP.Ternary
