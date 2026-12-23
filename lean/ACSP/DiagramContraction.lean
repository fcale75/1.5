import ACSP.DiagramShift

namespace ACSP.Polarization.Finiteness
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
variable {ι : Type} [DecidableEq ι]
namespace Diagram

variable {M : Finset ι → Submodule k V} {N : Finset ι → Submodule k W}

def insertAt (i : ι) (x : Finset ι → V) (J : Finset ι) : V :=
  if i ∈ J then 0 else x (insert i J)

theorem contraction [CharP k 2] (i : ι) (x : Finset ι → V) (hx : diff (k := k) x = 0) :
    diff (k := k) (insertAt i x) = x := by
  funext J
  change ∑ j ∈ J, insertAt i x (J.erase j) = x J
  by_cases hi : i ∈ J
  · rw [Finset.sum_eq_single_of_mem i hi]
    · simp [insertAt,Finset.insert_erase hi]
    · intro j _ ne
      exact ite_eq_left (Finset.mem_erase.mpr ⟨ne.symm,hi⟩)
  have h : ∑ j ∈ insert i J, x ((insert i J).erase j) = 0 := congrFun hx (insert i J)
  rw [Finset.sum_insert hi,Finset.erase_insert hi] at h
  apply add_left_cancel (a := x J)
  rw [twice (k := k),← h]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have ne : i ≠ j := fun e => hi (e.symm ▸ hj)
  rw [insertAt,ite_eq_right (fun h => hi (Finset.mem_of_mem_erase h)),
    Finset.erase_insert_of_ne ne]

theorem above [Fintype ι] (n : ℕ) (h : Fintype.card ι ≤ n) : small M n := by
  refine ⟨⊥,Submodule.fg_bot,fun x hx => ?_⟩
  have e : x = 0 := by
    funext J
    by_contra a
    have t := (hx.1.2 J a).2
    have := Finset.card_le_univ J
    omega
  rw [e]
  exact Submodule.zero_mem _

end Diagram
end
end ACSP.Polarization.Finiteness
