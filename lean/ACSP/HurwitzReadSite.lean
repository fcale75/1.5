import ACSP.HurwitzHighBits

/-!
# Evaluating one of the packed coordinates

A linear functional supported on one block of four basis
vectors extracts precisely that block of the packed integer.
-/
namespace ACSP.Hurwitz.FiniteModel
open Machine
noncomputable section
variable {k : Type} [Field k] [CharP k 2] (a : k)

omit [CharP k 2] in
theorem read_site {V : Type} [AddCommGroup V] [Module k V]
    (b : ℕ → V) (l : V →ₗ[k] k) (m j : ℕ) (le : 4*j+4 ≤ m)
    (values : ∀ i < m, l (b i) = if i/4 = j then a^(i%4) else 0) (n : ℕ) :
    l (∑ i ∈ Finset.range m, if n.testBit i then b i else 0) = readFour a (chunk n j) := by
  let s := (Finset.range 4).image (fun i => 4*j+i)
  have mem (i : ℕ) : i ∈ s ↔ i/4 = j := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨u,h,rfl⟩
      have := Finset.mem_range.mp h
      omega
    intro h
    exact ⟨i%4,Finset.mem_range.mpr (by omega),by omega⟩
  have sub : s ⊆ Finset.range m := by
    intro i hi
    have := (mem i).mp hi
    exact Finset.mem_range.mpr (by omega)
  rw [map_sum,← Finset.sum_subset sub]
  · unfold s
    rw [Finset.sum_image (by intro x _ y _ h; exact Nat.add_left_cancel h),readFour]
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [chunk_bit n j i h]
    split
    · rw [values _ (by omega),ite_eq_left (by omega),show (4*j+i)%4 = i by omega]
    exact map_zero _
  intro i hi off
  rw [mem] at off
  split
  · rw [values _ (Finset.mem_range.mp hi),ite_eq_right off]
  exact map_zero _


end
end ACSP.Hurwitz.FiniteModel
