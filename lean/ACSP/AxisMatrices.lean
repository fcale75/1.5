import ACSP.WeilRestriction

/-!
# Matrices on the last symplectic pair

The upper unipotent, diagonal torus and Weyl element in SL₂
become a single-entry shear, a rescaling and a coordinate exchange.
-/
namespace ACSP.Sp.Line
open Matrix Hermitian.QuaternionModel Shear Slices
open scoped Matrix
noncomputable section
variable {P : Type*} [Field P]

abbrev SL (P : Type*) [Field P] := SpecialLinearGroup (Fin 2) P

def n (r : P) : SL P := ⟨!![1,r;0,1],by simp [det_fin_two]⟩
def nOpp (r : P) : SL P := ⟨!![1,0;r,1],by simp [det_fin_two]⟩
def diag (r : Pˣ) : SL P := ⟨!![r.val,0;0,r.inv],by simp [det_fin_two]⟩
def weyl (P : Type*) [Field P] : SL P := ⟨!![0,-1;1,0],by simp [det_fin_two]⟩
def swapAt (c : Pˣ) : SL P := diag c⁻¹ * weyl P

theorem n_noncentral : n (1:P) ∉ Subgroup.center (SL P) := by
  intro h
  have eq := congrArg (fun g : SL P => g.val 0 0) (Subgroup.mem_center_iff.mp h (weyl P))
  change ((weyl P).val * (n (1:P)).val) 0 0 = ((n (1:P)).val * (weyl P).val) 0 0 at eq
  simp [n,weyl,Matrix.mul_apply,Fin.sum_univ_two] at eq

theorem lower_swap (c : Pˣ) (r : P) :
    swapAt c * nOpp (c.val * r) = n (c.inv * -r) * swapAt c := by
  apply Subtype.ext
  change ((diag c⁻¹).val * (weyl P).val) * (nOpp _).val =
    (n _).val * ((diag c⁻¹).val * (weyl P).val)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag,weyl,n,nOpp,Matrix.mul_apply,Fin.sum_univ_two,← mul_assoc]
  rw [mul_right_comm,inv_mul_cancel₀ c.ne_zero,one_mul]

variable {a : SL P →* GroupSp (Fin 3) P} (h : ActsOnPair 2 a)
include h

theorem identify (g : SL P) (u : GroupSp (Fin 3) P)
    (eq : ∀ x i, pairAt i (act u x) =
      if i = 2 then g.val *ᵥ pairAt i x else pairAt i x) : a g = u := by
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro j
  have e (i : Fin 3) := (h g (basis P j) i).trans (eq _ i).symm
  funext l
  rcases l with i|i
  · exact congrFun (e i) 0
  exact congrFun (e i) 1

theorem n_eq (r : P) :
    a (n r) = upper (single 2 2 r) (show (single 2 2 r : Mat P).IsSymm from transpose_single _ _ _) := by
  apply identify h
  intro x i
  obtain ⟨u,v,rfl⟩ := split x
  erw [upper_act,single_mulVec]
  fin_cases i <;> funext j <;> fin_cases j <;>
    simp [n,pairAt,mulVec,dotProduct,Fin.sum_univ_two]

theorem diag_eq (r : Pˣ) :
    a (diag r) = levi (gramMatrix ![1,1,r]) := by
  apply identify h
  intro x i
  fin_cases i <;> funext j <;> fin_cases j <;>
    simp [diag,pairAt,torus_left,torus_right,mulVec,dotProduct,Fin.sum_univ_two]

theorem weyl_eq : a (weyl P) = exchange P 2 := by
  apply identify h
  intro x i
  obtain ⟨u,v,rfl⟩ := split x
  unfold act
  rw [exchange_matrix,fromBlocks_mulVec]
  simp only [sub_mulVec,one_mulVec,neg_mulVec,single_mulVec]
  fin_cases i <;> funext j <;> fin_cases j <;>
    simp [weyl,pairAt,mulVec,dotProduct,Fin.sum_univ_two]

end
end ACSP.Sp.Line
