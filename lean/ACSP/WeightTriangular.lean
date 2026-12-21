import ACSP.WeightRows

/-! # The triangular change of splitting is invertible -/
namespace ACSP.Detection
open Module Filter Topology IsUltrametricDist
noncomputable section
variable {G K : Type} [Group G] [TopologicalSpace G] [NontriviallyNormedField K]
    {τ : Kˣ →* G}

namespace WeightGroups

variable {I V : Type} [NormedAddCommGroup V] [NormedSpace K V]

namespace Grading
variable (D : Grading τ I V)


variable [Fintype I] {g : G} (h : D.Good g)

def changeBasis : V →ₗ[K] V :=
  D.b.constr K (fun i => D.lift h (D.w i) (D.b i))

theorem change_basis (i : I) :
    D.changeBasis h (D.b i) = D.lift h (D.w i) (D.b i) :=
  D.b.constr_basis K _ i

theorem change_pure (n : ℤ) {x : V} (a : x ∈ D.fil n) (b : x ∈ D.opposite.fil (-n)) :
    D.changeBasis h x = D.lift h n x := by
  rw [← D.decompose x,map_sum,map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [map_smul,map_smul]
  rcases lt_trichotomy (D.w i) n with l|e|r
  · have zero : D.coord i x = 0 := b i (neg_lt_neg l)
    rw [zero,zero_smul,zero_smul]
  · rw [D.change_basis,e]
  rw [a i r,zero_smul,zero_smul]

theorem drops {n : ℤ} {x : V} (a : x ∈ D.fil n) :
    D.changeBasis h x - x ∈ D.fil (n-1) := by
  refine D.sends (D.changeBasis h - LinearMap.id) _ (fun i hi => ?_) a
  rw [LinearMap.sub_apply,LinearMap.id_apply,D.change_basis]
  exact D.mono (by omega : D.w i - 1 ≤ n - 1) (D.lower h _ _)

theorem opposite_raises (i : I) :
    D.act g (D.changeBasis h (D.b i)) ∈ D.opposite.fil (-D.w i) := by
  rw [D.change_basis]
  exact D.upper h _ (D.opposite.basis_mem i)

theorem injective : Function.Injective (D.changeBasis h) := by
  classical
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  by_contra ne
  let s := Finset.univ.filter fun i => D.coord i x ≠ 0
  have nonempty : s.Nonempty := by
    by_contra empty
    apply ne
    apply D.b.ext_elem
    intro i
    change D.coord i x = D.coord i 0
    rw [map_zero]
    exact of_not_not fun e => empty ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,e⟩⟩
  obtain ⟨i,hi,top⟩ := Finset.exists_max_image s D.w nonempty
  have mem : x ∈ D.fil (D.w i) := fun j gt =>
    of_not_not fun e => gt.not_ge (top j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,e⟩))
  have small := D.drops h mem i (by omega)
  rw [hx,map_sub,map_zero,zero_sub,neg_eq_zero] at small
  exact (Finset.mem_filter.mp hi).2 small

def triangular : V ≃ₗ[K] V :=
  letI := Module.Finite.of_basis D.b
  LinearEquiv.ofInjectiveEndo (D.changeBasis h) (D.injective h)

end Grading
end WeightGroups
end
end ACSP.Detection
