import ACSP.HurwitzCubic
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # The matrix of relations on the two generator values

Rows are indexed by relators and coordinates, columns by the two
generators and coordinates. A repeated or freely trivial word would
have no effect on the kernel.
-/
namespace ACSP.Hurwitz.Words
open Presentation groupCohomology Module
noncomputable section
variable {k : Type} [Field k] (V : Rep.{0} k H)

abbrev Row := Fin words.length

def stack : (Gen → V) →ₗ[k] (Row → V) :=
  LinearMap.pi fun r => derivative V (words.get r)

theorem stack_kernel : (stack V).ker = (equations V).ker := by
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro h
    funext r
    obtain ⟨i,e⟩ := List.mem_iff_get.mp (show r.val ∈ words from r.property)
    change value V x r.val = 0
    rw [← e]
    exact congrFun h i
  intro h
  funext i
  exact congrFun h ⟨words.get i,words.get_mem i⟩

theorem stack_value (x : Gen → V) (i : Row) :
    stack V x i =
      ((relations (letters V x false) (letters V x true)).get
        ⟨i.val,by rw [length]; exact i.isLt⟩).vec := by
  have e : (words.map (FreeGroup.lift (letters V x))) =
      relations (letters V x false) (letters V x true) := by
    rw [words,map_relations,FreeGroup.lift_apply_of,FreeGroup.lift_apply_of]
  change (FreeGroup.lift (letters V x) (words.get i)).vec = _
  have h := congrArg (fun l => l[i.val]?) e
  rw [List.getElem?_map,List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem (by rw [length]; exact i.isLt)] at h
  exact congrArg Aff.vec (Option.some.inj h)

variable {X : Type} [Fintype X] [DecidableEq X] (b : Basis X k V)

def matrix : Matrix (Σ _ : Row, X) (Σ _ : Gen, X) k :=
  LinearMap.toMatrix (Pi.basis (fun _ : Gen => b)) (Pi.basis (fun _ : Row => b)) (stack V)

theorem matrix_entry (i : Row) (s : X) (j : Gen) (t : X) :
    matrix V b ⟨i,s⟩ ⟨j,t⟩ = b.repr (value V (Pi.single j (b t)) (words.get i)) s := by
  rw [matrix,LinearMap.toMatrix_apply,Pi.basis_repr,Pi.basis_apply]
  rfl

theorem matrix_rank : (matrix V b).rank = finrank k (equations V).range := by
  let : FiniteDimensional k V := Module.Finite.of_basis b
  rw [matrix,Matrix.rank_eq_finrank_range_toLin _ (Pi.basis (fun _ : Row => b))
    (Pi.basis (fun _ : Gen => b)),Matrix.toLin_toMatrix]
  have h := (stack V).finrank_range_add_finrank_ker
  rw [stack_kernel] at h
  exact Nat.add_right_cancel (h.trans (equations V).finrank_range_add_finrank_ker.symm)

theorem rank_formula (free : ∀ x : V, V.ρ A x = x → V.ρ B x = x → x = 0) :
    finrank k (H1 V) + (matrix V b).rank = Fintype.card X := by
  let : FiniteDimensional k V := Module.Finite.of_basis b
  rw [matrix_rank,two_generators V (by decide) (fun x h => free x (h false) (h true))]
  exact finrank_eq_card_basis b

end
end ACSP.Hurwitz.Words
