import ACSP.HurwitzChangeGenerators

/-!
# A finite witness for the orders in the Hurwitz presentation

The permutations were obtained by reducing the matrices modulo 1+i.
Number the 27 nonzero isotropic vectors over the field of four elements
in lexicographic order with digits 0, 1, σ, σ². Only the permutation
tables and their relations are needed for the proof.
-/
namespace ACSP.Hurwitz.Words
noncomputable section
variable {G D : Type} [Group G] [Group D]

namespace Residue
abbrev P := Equiv.Perm (Fin 27)

def r : P where
  toFun := ![0,1,2,3,4,7,8,9,10,5,6,11,12,15,16,17,18,13,14,19,20,23,24,25,26,21,22]
  invFun := ![0,1,2,3,4,9,10,5,6,7,8,11,12,17,18,13,14,15,16,19,20,25,26,21,22,23,24]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def c : P where
  toFun := ![1,2,0,11,12,16,15,18,17,14,13,19,20,24,23,26,25,22,21,3,4,7,8,9,10,5,6]
  invFun := ![2,0,1,19,20,25,26,21,22,23,24,3,4,10,9,6,5,8,7,11,12,18,17,14,13,16,15]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def t : P where
  toFun := ![21,7,18,3,13,9,16,12,6,22,2,11,24,0,8,25,14,15,20,19,10,4,26,17,1,23,5]
  invFun := ![13,24,10,3,21,26,8,1,14,5,20,11,7,4,16,17,6,23,2,19,18,0,9,25,12,15,22]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def s : P where
  toFun := ![23,9,14,3,15,24,2,5,18,12,8,11,26,17,20,0,10,21,16,19,6,25,7,4,22,13,1]
  invFun := ![15,26,6,3,23,7,20,22,10,1,16,11,9,25,2,4,18,13,8,19,14,17,24,0,5,21,12]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def z : P where
  toFun := ![4,12,20,3,0,22,14,24,16,26,18,11,1,21,6,23,8,25,10,19,2,13,5,15,7,17,9]
  invFun := ![4,12,20,3,0,22,14,24,16,26,18,11,1,21,6,23,8,25,10,19,2,13,5,15,7,17,9]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def w : P where
  toFun := ![3,11,19,0,4,13,21,15,23,17,25,1,12,5,22,7,24,9,26,2,20,6,14,8,16,10,18]
  invFun := ![3,11,19,0,4,13,21,15,23,17,25,1,12,5,22,7,24,9,26,2,20,6,14,8,16,10,18]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def model : Thirteen P := ⟨1,r,1,c,t,t,t,t,s,z,z,z,w⟩

set_option maxHeartbeats 1600000 in
theorem check : model.Valid := by
  have test : model.full.all (fun g => decide (∀ j : Fin 27, g j = j)) = true := by
    decide +kernel
  intro g hg
  apply Equiv.Perm.ext
  exact of_decide_eq_true (List.all_eq_true.mp test g hg)

end Residue

end
end ACSP.Hurwitz.Words
