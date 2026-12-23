import ACSP.DihedralOrderResidue

/-! # A stable lattice for the two-dimensional local representation

Generate it by the columns of the images of an integral basis of the
order. It contains the two standard columns because the order contains 1.
-/
namespace ACSP.Hermitian.Orders
open Module Submodule Matrix
open scoped Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {S : Type} [Ring S] {I : Type} [Finite I]
    (b : Basis I ℤ S) (f : S →+* Matrix (Fin 2) (Fin 2) ℚ_[p])
local notation "e" => Pi.basisFun ℚ_[p] (Fin 2)
local notation "V" => Fin 2 → ℚ_[p]

def columns (a : I × Fin 2) : V := f (b a.1) *ᵥ e a.2

def columnSpan : Submodule ℤ_[p] (V) :=
  Submodule.span ℤ_[p] (Set.range (columns b f))

omit [Finite I] in
theorem column_mem (x : S) (j : Fin 2) :
    f x *ᵥ e j ∈ columnSpan b f := by
  have h : x ∈ Submodule.span ℤ (Set.range b) := by rw [b.span_eq]; trivial
  induction h using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    exact Submodule.subset_span (show columns b f (i,j) ∈ Set.range (columns b f) from ⟨_,rfl⟩)
  | zero => rw [map_zero,zero_mulVec]; exact (columnSpan b f).zero_mem
  | add x y _ _ hx hy =>
    rw [map_add,add_mulVec]
    exact (columnSpan b f).add_mem hx hy
  | smul z x _ hx =>
    rw [map_zsmul,smul_mulVec]
    exact (columnSpan b f).toAddSubgroup.zsmul_mem hx _

theorem column_lattice : Submodule.IsLattice ℚ_[p] (columnSpan b f) where
  fg := fg_span (Set.finite_range _)
  span_eq_top := by
    apply top_unique
    rw [← (e).span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    have h := column_mem b f 1 i
    rwa [map_one,one_mulVec] at h

omit [Finite I] in
theorem column_stable (x : S) (v : V) (hv : v ∈ columnSpan b f) :
    f x *ᵥ v ∈ columnSpan b f := by
  induction hv using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨⟨i,j⟩,rfl⟩ := ha
    change f x *ᵥ (f (b i) *ᵥ e j) ∈ _
    rw [mulVec_mulVec,← map_mul]
    exact column_mem b f _ _
  | zero => rw [mulVec_zero]; exact (columnSpan b f).zero_mem
  | add x y _ _ hx hy =>
    rw [mulVec_add]
    exact (columnSpan b f).add_mem hx hy
  | smul z a _ ha =>
    rw [mulVec_smul]
    exact (columnSpan b f).smul_mem z ha

end
end ACSP.Hermitian.Orders
