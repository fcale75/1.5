import ACSP.PairTopology
import ACSP.SliceModel

/-!
# The copy of Sp₄ acting on the last two pairs

Move the fixed pair to the front. The coordinates used in the
Schrödinger representation are now the ones with first entry one.
-/
namespace ACSP.Sp.Jacobi
open Matrix Shear Slices
open scoped Matrix
noncomputable section
variable {P : Type*} [Field P]

abbrev Four (P : Type*) := Vec (Fin 2) P
abbrev Six (P : Type*) := Vec (Fin 3) P

def pack (a : P) (u : Four P) (b : P) : Six P :=
  Sum.elim ![a,u (.inl 0),u (.inl 1)] ![b,u (.inr 0),u (.inr 1)]

omit [Field P] in
theorem unpack (x : Six P) : ∃ a u b, x = pack a u b := by
  refine ⟨x (.inl 0),Sum.elim (fun i => x (.inl i.succ)) (fun i => x (.inr i.succ)),
    x (.inr 0),?_⟩
  funext j
  rcases j with j|j <;> fin_cases j <;> rfl

theorem ext_pack {g h : GroupSp (Fin 3) P}
    (eq : ∀ a u b, act g (pack a u b) = act h (pack a u b)) : g = h := by
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro j
  obtain ⟨a,u,b,e⟩ := unpack (basis P j)
  change act g (basis P j) = act h (basis P j)
  rw [e,eq]

def rotation (P : Type*) [Field P] : GL (Fin 3) P where
  val := !![0,0,1; 1,0,0; 0,1,0]
  inv := !![0,1,0; 0,0,1; 1,0,0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_three,one_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_three,one_apply]

theorem levi_apply {I : Type*} [Fintype I] [DecidableEq I] (A : GL I P) (x y : I → P) :
    act (levi A) (Sum.elim x y) = Sum.elim (A.val *ᵥ x) (A.invᵀ *ᵥ y) := by
  simp [act,levi,fromBlocks_mulVec]

theorem rotation_apply (a : P) (u : Four P) (b : P) :
    act (levi (rotation P)) (appendPair u ![a,b]) = pack a u b := by
  unfold appendPair pack
  rw [levi_apply]
  funext j
  rcases j with j|j <;> fin_cases j <;>
    simp [rotation,mulVec,dotProduct,Fin.sum_univ_three,Fin.snoc]

def complement (P : Type*) [Field P] :
    GroupSp (Fin 2) P →* GroupSp (Fin 3) P :=
  (MulAut.conj (levi (rotation P))).toMonoidHom.comp (extendPair 2 P)

theorem complement_apply (g : GroupSp (Fin 2) P) (a : P) (u : Four P) (b : P) :
    act (complement P g) (pack a u b) = pack a (act g u) b := by
  change act (levi (rotation P) * extendPair 2 P g * (levi (rotation P))⁻¹) _ = _
  rw [← rotation_apply,← act_mul,inv_mul_cancel_right,act_mul,extendPair_act,
    prefix_append,pair_append,rotation_apply]

theorem continuous_complement [TopologicalSpace P] [IsTopologicalRing P] :
    Continuous (complement P) :=
  (continuous_const.mul continuous_extendPair).mul continuous_const

end
end ACSP.Sp.Jacobi
