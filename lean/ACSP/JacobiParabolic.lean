import ACSP.JacobiAction

/-!
# Upper shears and changes of variables on the two free coordinates
-/
namespace ACSP.Sp.Jacobi
open Matrix Slices Shear
open scoped Matrix
noncomputable section
variable {P : Type*} [Field P]

def pad (B : Matrix (Fin 2) (Fin 2) P) : Mat P :=
  !![0,0,0; 0,B 0 0,B 0 1; 0,B 1 0,B 1 1]

theorem pad_symm {B : Matrix (Fin 2) (Fin 2) P} (h : B.IsSymm) : (pad B).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact h.apply _ _

theorem lift_upper (B : Matrix (Fin 2) (Fin 2) P) (h : B.IsSymm) :
    complement P (upper B h) = upper (pad B) (pad_symm h) := by
  apply ext_pack
  intro a u b
  obtain ⟨x,y,rfl⟩ := split u
  rw [complement_apply,upper_act,pack,pack,upper_act]
  funext i
  rcases i with i|i
  · simp only [Sum.elim_inl,Pi.add_apply,mulVec,dotProduct,Fin.sum_univ_three,Fin.sum_univ_two]
    fin_cases i <;> simp [pad]
  fin_cases i <;> rfl

theorem pad_phase (B : Matrix (Fin 2) (Fin 2) P) (c : P) (u : Space P) :
    trace (point c u.val * pad B) = c * (free u ⬝ᵥ B *ᵥ free u) := by
  simp [trace,Matrix.mul_apply,point,pad,Fin.sum_univ_three,dotProduct,mulVec,Fin.sum_univ_two,free]
  ring

def corner (A : GL (Fin 3) P) := A.val.submatrix Fin.succ Fin.succ

theorem first_column {A : GL (Fin 3) P} (h : fixesCol A) (i : Fin 3) :
    A.val i 0 = (1 : Mat P) i 0 := by
  have eq := congrFun h i
  simpa [first,Matrix.col,mulVec_single_one,Pi.single_apply,one_apply] using eq

theorem first_row {A : GL (Fin 3) P} (h : fixesRow A) (i : Fin 3) :
    A.val 0 i = (1 : Mat P) 0 i := by
  have eq := congrFun h i
  simpa [first,Matrix.col,mulVec_single_one,Pi.single_apply,one_apply,eq_comm] using eq

theorem corner_inv {A : GL (Fin 3) P} (h : fixesCol A) :
    corner A * corner A⁻¹ = 1 := by
  ext i j
  have e := congrFun (congrFun A.val_inv i.succ) j.succ
  rw [Matrix.mul_apply,Fin.sum_univ_succ,first_column h,one_apply_ne (Fin.succ_ne_zero _),
    zero_mul,zero_add] at e
  simpa only [corner,Matrix.mul_apply,submatrix_apply,
    one_apply,Fin.succ_inj] using! e

def tailGL {A : GL (Fin 3) P} (h : fixesCol A) : GL (Fin 2) P :=
  ⟨corner A,corner A⁻¹,corner_inv h,by simpa using corner_inv h.inv⟩

theorem lift_levi (A : GL (Fin 3) P) (r : fixesRow A) (h : fixesCol A) :
    complement P (levi (tailGL h)) = levi A := by
  apply ext_pack
  intro a u b
  obtain ⟨x,y,rfl⟩ := split u
  rw [complement_apply,levi_apply,pack,pack,levi_apply]
  have col : ∀ i, (A.val)⁻¹ i 0 = (1 : Mat P) i 0 := by simpa using first_column h.inv
  have row : ∀ i, (A.val)⁻¹ 0 i = (1 : Mat P) 0 i := by simpa using first_row r.inv
  funext i
  rcases i with i|i <;> fin_cases i <;>
    simp [tailGL,corner,mulVec,dotProduct,Fin.sum_univ_three,Fin.sum_univ_two,
      first_column h,first_row r,col,row,one_apply]

end
end ACSP.Sp.Jacobi
