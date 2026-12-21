import ACSP.PairStabilizer

/-!
# Topology of the stabilizer of a symplectic pair
-/
namespace ACSP.Sp
open Topology Matrix
open scoped Matrix
noncomputable section
variable {n : ℕ} {P : Type*} [TopologicalSpace P]

theorem continuous_prefix : Continuous (prefixVec (n := n) (P := P)) := by
  apply continuous_pi
  rintro (i|i) <;> exact continuous_apply _

theorem continuous_append (z : Fin 2 → P) :
    Continuous (fun x : Vec (Fin n) P => appendPair x z) := by
  apply continuous_pi
  rintro (i|i) <;> cases i using Fin.lastCases <;>
    simp only [appendPair,Sum.elim_inl,Sum.elim_inr,Fin.snoc_last,Fin.snoc_castSucc,
      Function.comp_apply] <;> first | exact continuous_const | exact continuous_apply _

theorem continuous_pairAt (i : Fin (n+1)) : Continuous (pairAt (P := P) i) := by
  apply continuous_pi
  intro j
  fin_cases j <;> exact continuous_apply _

variable [Field P] [IsTopologicalRing P]

theorem continuous_extendPair : Continuous (extendPair n P) := by
  apply IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr
  apply continuous_matrix
  intro i j
  let x := basis P j
  have a : Continuous (fun g : GroupSp (Fin n) P => act (extendPair n P g) x) := by
    simp only [extendPair_act]
    exact (continuous_append _).comp (continuous_subtype_val.matrix_mulVec continuous_const)
  simp only [act,x,basis,mulVec_single_one] at a
  exact (continuous_apply i).comp a

theorem embedding_extendPair : IsEmbedding (extendPair n P) := by
  let read := fun g : GroupSp (Fin (n+1)) P =>
    Matrix.of fun i j : Fin n ⊕ Fin n => prefixVec (act g (appendPair (basis P j) 0)) i
  have cr : Continuous read := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply i).comp (continuous_prefix.comp
      (continuous_subtype_val.matrix_mulVec continuous_const))
  apply IsEmbedding.of_comp continuous_extendPair cr
  have eq : read ∘ (extendPair n P) = Subtype.val := by
    funext g
    ext i j
    change prefixVec (act (extendPair n P g) (appendPair (basis P j) 0)) i = g.val i j
    rw [extendPair_act,prefix_append,prefix_append,act,basis,mulVec_single_one]
    rfl
  rw [eq]
  exact IsEmbedding.subtypeVal

theorem closed_extendPair [T2Space P] :
    IsClosed ((extendPair n P).range : Set (GroupSp (Fin (n+1)) P)) := by
  have eq : ((extendPair n P).range : Set (GroupSp (Fin (n+1)) P)) =
      ⋂ x, {g | pairAt (Fin.last n) (act g x) = pairAt (Fin.last n) x} := by
    ext g
    simp only [Set.mem_iInter,Set.mem_ofPred_eq,SetLike.mem_coe,extendPair_range]
  rw [eq]
  exact isClosed_iInter fun x => isClosed_eq
    ((continuous_pairAt _).comp (continuous_subtype_val.matrix_mulVec continuous_const))
    continuous_const

end
end ACSP.Sp
