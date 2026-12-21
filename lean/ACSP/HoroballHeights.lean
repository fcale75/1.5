import ACSP.HoroballComplement
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Max

/-! # Keeping only the largest open horoball at each cusp

If two height functions are small together, assume they are identical
or strictly ordered everywhere. Finiteness at a single point of overlap
suffices to find a largest open horoball containing that point.
-/
namespace ACSP.Arithmetic.Horoball
open Set
variable {X ι : Type} (l : ι → X → ℝ) (r : ℝ)

def thick : Set X := {x | ∀ i, r ≤ l i x}

def minimal : Set (X → ℝ) :=
  {f | f ∈ range l ∧ ¬ ∃ j, ∀ x, l j x < f x}

def deleted (f : minimal l) : Set X := {x | f.val x < r}

theorem thick_eq (fin : ∀ x, {i | l i x < r}.Finite) :
    thick l r = outside (deleted l r) := by
  classical
  ext x
  constructor
  · rintro h ⟨_,⟨i,rfl⟩,_⟩
    exact not_lt.mpr (h i)
  intro h i
  by_contra! a
  let s := (fin x).toFinset
  have hi : i ∈ s := (fin x).mem_toFinset.mpr a
  obtain ⟨j,hj,best⟩ := Finset.exists_min_image s (fun k => l k x) ⟨i,hi⟩
  have b : l j x < r := (best i hi).trans_lt a
  have m : l j ∈ minimal l := by
    refine ⟨⟨j,rfl⟩,?_⟩
    rintro ⟨k,hk⟩
    exact (hk x).not_ge (best k ((fin x).mem_toFinset.mpr ((hk x).trans b)))
  exact h ⟨l j,m⟩ b

variable [TopologicalSpace X] [PreconnectedSpace X] [LocallyConnectedSpace X]

theorem thick_connected (fin : ∀ x, {i | l i x < r}.Finite)
    (base : (thick l r).Nonempty) (ct : ∀ i, Continuous (l i))
    (slice : ∀ i, IsPreconnected {x | l i x = r})
    (order : ∀ i j x, l i x ≤ r → l j x ≤ r →
      l i = l j ∨ (∀ y, l i y < l j y) ∨ ∀ y, l j y < l i y) :
    IsConnected (thick l r) := by
  rw [thick_eq l r fin] at base ⊢
  apply connected (deleted l r) (fun f => {x | f.val x = r}) _ _ _ _ _ base
  · rintro ⟨_,⟨i,rfl⟩,_⟩
    exact isOpen_lt (ct i) continuous_const
  · rintro ⟨_,⟨i,rfl⟩,_⟩
    exact frontier_lt_subset_eq (ct i) continuous_const
  · rintro ⟨_,⟨i,rfl⟩,mi⟩ ⟨_,⟨j,rfl⟩,mj⟩ ⟨x,hi,hj⟩
    change l i x < r at hi
    change l j x < r at hj
    rcases order i j x hi.le hj.le with e | a | b
    · exact Subtype.ext e
    · exact (mj ⟨i,a⟩).elim
    exact (mi ⟨j,b⟩).elim
  · rintro ⟨_,⟨i,rfl⟩,mi⟩ x hx ⟨_,⟨j,rfl⟩,_⟩ hj
    change l i x = r at hx
    change l j x < r at hj
    rcases order i j x hx.le hj.le with e | a | b
    · rw [e] at hx
      exact hj.ne hx
    · exact (a x).not_ge (hj.le.trans hx.ge)
    exact mi ⟨j,b⟩
  rintro ⟨_,⟨i,rfl⟩,_⟩
  exact slice i

end ACSP.Arithmetic.Horoball
