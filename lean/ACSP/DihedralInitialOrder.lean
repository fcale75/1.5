import ACSP.DihedralOrderLattice

/-! # The left order of the stable lattice contains the chosen pure element -/
namespace ACSP.Hermitian.Orders
open Module Submodule
open scoped nonZeroDivisors
noncomputable section
variable {D : Type} [DivisionRing D] [Algebra ℚ D]

def Full (S : Subalgebra ℤ D) : Prop := ∀ x : D, ∃ z : ℤ, z ≠ 0 ∧ z • x ∈ S

def IsOrder (S : Subalgebra ℤ D) : Prop := S.toSubmodule.FG ∧ Full S

def leftOrder (L : Submodule ℤ D) : Subalgebra ℤ D where
  carrier := {x | ∀ y ∈ L, x*y ∈ L}
  mul_mem' := by
    intro a b ha hb y hy
    rw [mul_assoc]
    exact ha _ (hb y hy)
  one_mem' := fun y hy => by rwa [one_mul]
  add_mem' := by
    intro a b ha hb y hy
    rw [add_mul]
    exact L.add_mem (ha _ hy) (hb _ hy)
  zero_mem' := fun y _ => by rw [zero_mul]; exact L.zero_mem
  algebraMap_mem' := fun z y hy => by rw [← Algebra.smul_def]; exact L.smul_mem z hy

variable {I : Type} [Fintype I] (b : Basis I ℚ D)

theorem left_order_full (L : Submodule ℤ D) (fg : L.FG)
    (large : Submodule.span ℤ (Set.range b) ≤ L) : Full (leftOrder L) := by
  obtain ⟨k,t,ht⟩ := Submodule.fg_iff_exists_fin_generating_family.mp fg
  intro x
  obtain ⟨z,nz,hz⟩ := clear_family b (fun i => x * t i)
  refine ⟨z,nz,?_⟩
  intro y hy
  have inc : L ≤ L.comap (LinearMap.mulLeft ℤ (z • x)) := by
    conv_lhs => rw [← ht]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change (z • x)*t i ∈ L
    rw [smul_mul_assoc]
    exact large (hz i)
  exact inc hy

include b in
theorem initial_order {u : D} {n : ℕ} (sq : u*u = -(n : D)) :
    ∃ S : Subalgebra ℤ D, IsOrder S ∧ u ∈ S := by
  obtain ⟨L,fg,one,large,stable⟩ := stable_lattice b sq
  have le : (leftOrder L).toSubmodule ≤ L := by
    intro x hx
    simpa using (show x * 1 ∈ L from hx _ one)
  exact ⟨leftOrder L,⟨fg.of_le le,left_order_full b L fg large⟩,stable⟩

end
end ACSP.Hermitian.Orders
