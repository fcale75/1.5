import ACSP.MovePair
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Every matrix unit is the difference of two symplectic matrices -/
namespace ACSP.Hurwitz.SymplecticTrace
open Matrix Sp
noncomputable section
variable {I K Γ : Type} [Fintype I] [DecidableEq I] [Field K] [Group Γ]
local notation "M₀" => Matrix (I ⊕ I) (I ⊕ I) K
local notation "G₀" => GroupSp I K
local notation "V₀" => Vec I K

theorem difference (i j : I ⊕ I) :
    ∃ g h : G₀, g.val - h.val = single i j 1 := by
  let v := J I K *ᵥ basis K j
  have nv : v ≠ 0 := by
    intro e
    have a : form v (basis K j) = 1 := (partner j _).trans (by simp [basis])
    rw [e,form,zero_dotProduct] at a
    exact zero_ne_one a
  have ni : basis K i ≠ 0 := by
    intro e
    have h := congrFun e i
    simp [basis] at h
  obtain ⟨g,move⟩ := RankOne.move_vector nv ni
  obtain ⟨t,_,actT⟩ := all_transvections (H := ⊤) (fun _ _ => trivial) (fun _ _ => trivial) v 1
  refine ⟨g*t,g,?_⟩
  apply Matrix.ext_of_mulVec_single
  intro k
  rw [sub_mulVec]
  change act (g*t) (basis K k) - act g (basis K k) = _
  rw [act_mul,actT,one_mul]
  unfold act at move ⊢
  rw [mulVec_add,mulVec_smul,move,add_sub_cancel_left]
  unfold v
  rw [partner]
  by_cases eq : k = j
  · subst k
    funext l
    simp [basis,Pi.single_apply,Matrix.single_apply,eq_comm]
  funext l
  simp [basis,Pi.single_apply,Ne.symm eq]

theorem separation {A B : M₀} (test : ∀ g : G₀, (g.val * A).trace = (g.val * B).trace) :
    A = B := by
  apply Matrix.ext
  intro i j
  obtain ⟨g,h,e⟩ := difference (K := K) j i
  have t : ((g.val-h.val)*A).trace = ((g.val-h.val)*B).trace := by
    rw [sub_mul,sub_mul,trace_sub,trace_sub,test,test]
  rw [e,trace_single_mul,trace_single_mul,one_smul,one_smul] at t
  exact t

end
end ACSP.Hurwitz.SymplecticTrace
