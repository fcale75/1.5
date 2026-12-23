import ACSP.DiagramContraction
import Mathlib.LinearAlgebra.Finsupp.Defs

namespace ACSP.Polarization.Finiteness
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
variable {ι : Type} [DecidableEq ι]
namespace Diagram

variable {L : Type} (D : L → Set ι)

/-- Each monomial can occur exactly on intersections where all its
negative coordinates have been inverted. -/
def monomials (k : Type) [Field k] (J : Finset ι) : Submodule k (L →₀ k) where
  carrier := {x | ∀ l, x l ≠ 0 → D l ⊆ J}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy l h
    by_cases e : x l = 0
    · exact hy l (by simpa [e] using h)
    · exact hx l e
  smul_mem' := by
    intro c x hx l h
    exact hx l (fun e => h (by simp [e]))

omit [DecidableEq ι] in
theorem mono_monomials : Monotone (monomials D k) :=
  fun _ _ le _ m l h => Set.Subset.trans (m l h) (Finset.coe_subset.mpr le)

omit [DecidableEq ι] in
theorem single_mem (J : Finset ι) (l : L) (c : k) (h : D l ⊆ J) :
    Finsupp.single l c ∈ monomials D k J := by
  intro b hb
  by_cases e : l = b
  · exact e ▸ h
  · exact False.elim (hb (Finsupp.single_eq_of_ne (Ne.symm e)))

def component (l : L) : (L →₀ k) →ₗ[k] (L →₀ k) :=
  (Finsupp.lsingle l).comp (Finsupp.lapply l)

theorem mixed [CharP k 2] (n : ℕ) (x : Finset ι → L →₀ k)
    (hx : x ∈ cycles (monomials D k) n) (l : L) (a : (D l).Nonempty) (i : ι) (hi : i ∉ D l) :
    act (component l) x ∈ boundaries (monomials D k) n := by
  let z := act (component l) x
  have hz : diff (k := k) z = 0 := by
    unfold z
    rw [commute,show diff (k := k) x = 0 from hx.2,map_zero]
  have aux (J : Finset ι) (h : insertAt i z J ≠ 0) :
      i ∉ J ∧ x (insert i J) l ≠ 0 ∧ D l ⊆ J := by
    have m : i ∉ J := fun m => h (ite_eq_left m)
    rw [insertAt,ite_eq_right m] at h
    change Finsupp.single l (x (insert i J) l) ≠ 0 at h
    have ne : x (insert i J) l ≠ 0 := fun e => h (by rw [e,Finsupp.single_zero])
    refine ⟨m,ne,fun j hj => ?_⟩
    have t := hx.1.1 (insert i J) l ne hj
    exact (Finset.mem_insert.mp t).resolve_left fun e => hi (e ▸ hj)
  refine ⟨insertAt i z,⟨fun J => ?_,fun J h => ?_⟩,contraction i z hz⟩
  · by_cases e : insertAt i z J = 0
    · rw [e]
      exact Submodule.zero_mem _
    obtain ⟨m,_,b⟩ := aux J e
    rw [insertAt,ite_eq_right m]
    exact single_mem D J l _ b
  · obtain ⟨m,ne,b⟩ := aux J h
    obtain ⟨j,hj⟩ := a
    have t := (hx.1.2 (insert i J) (fun e => ne (by rw [e];rfl))).2
    rw [Finset.card_insert_of_notMem m] at t
    exact ⟨⟨j,b hj⟩,by omega⟩

end Diagram
end
end ACSP.Polarization.Finiteness
