import ACSP.DihedralOrderTrace

/-! # A full lattice stable under u when u² is a rational integer -/
namespace ACSP.Hermitian.Orders
open Module Submodule
open scoped nonZeroDivisors
noncomputable section
variable {D : Type} [DivisionRing D] [Algebra ℚ D]

variable {I : Type} [Fintype I] (b : Basis I ℚ D)

theorem clear_family {J : Type} [Finite J] (x : J → D) :
    ∃ z : ℤ, z ≠ 0 ∧ ∀ j, z • x j ∈ Submodule.span ℤ (Set.range b) := by
  obtain ⟨z,hz⟩ := IsLocalization.exist_integer_multiples_of_finite ℤ⁰
    (fun ji : J × I => b.repr (x ji.1) ji.2)
  refine ⟨z.val,mem_nonZeroDivisors_iff_ne_zero.mp z.property,?_⟩
  intro j
  rw [Basis.mem_span_iff_repr_mem ℤ b]
  intro i
  rw [map_zsmul,Finsupp.smul_apply]
  exact hz (j,i)

def enlarged (L : Submodule ℤ D) (u : D) :=
  L ⊔ L.map (LinearMap.mulLeft ℤ u)

omit [Algebra ℚ D] in
theorem enlarged_stable (L : Submodule ℤ D) {u : D} {n : ℕ} (sq : u*u = -(n : D))
    (y : D) (hy : y ∈ enlarged L u) : u*y ∈ enlarged L u := by
  obtain ⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hy
  rw [LinearMap.mulLeft_apply,mul_add,← mul_assoc,sq]
  apply Submodule.add_mem
  · exact Submodule.mem_sup_right ⟨a,ha,rfl⟩
  apply Submodule.mem_sup_left
  rw [neg_mul,← nsmul_eq_mul]
  exact L.neg_mem (L.nsmul_mem hb _)

include b in
theorem stable_lattice {u : D} {n : ℕ} (sq : u*u = -(n : D)) :
    ∃ L : Submodule ℤ D, L.FG ∧ 1 ∈ L ∧ Submodule.span ℤ (Set.range b) ≤ L ∧
      ∀ y ∈ L, u*y ∈ L := by
  let W := Submodule.span ℤ (Set.range b)
  let M := W ⊔ Submodule.span ℤ {(1 : D)}
  have fg : M.FG := (fg_span (Set.finite_range b)).sup (fg_span_singleton _)
  exact ⟨enlarged M u,fg.sup (fg.map _),
    Submodule.mem_sup_left (Submodule.mem_sup_right (mem_span_singleton_self _)),
    le_sup_left.trans le_sup_left,enlarged_stable M sq⟩

end
end ACSP.Hermitian.Orders
