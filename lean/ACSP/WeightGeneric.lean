import ACSP.WeightFactorization
import ACSP.WeightLaurent

/-! # Two triangular decompositions suffice for torus conjugates -/
namespace ACSP.Detection
open Module Filter Topology IsUltrametricDist
noncomputable section
variable {G K : Type} [Group G] [TopologicalSpace G] [NontriviallyNormedField K]
    {τ : Kˣ →* G}

namespace WeightGroups

variable {I V : Type} [NormedAddCommGroup V] [NormedSpace K V]

namespace Grading
variable (D : Grading τ I V)


variable [Fintype I]

theorem regular_entry (g : G) (x : V) (i : I) :
    (fun u => D.coord i (D.act g (D.act (τ u) x))) ∈ regular K := by
  rw [← D.decompose x]
  simp only [map_sum,map_smul,D.eigen,smul_eq_mul]
  apply regular_sum
  intro j
  exact (regular K).mul_mem (constant _) ((regular K).mul_mem (power _) (constant _))

theorem regular_row (g : G) (s : I → Bool) (i j : I) :
    (fun u => D.coord i (D.rows (g * τ u * g⁻¹) s (D.b j))) ∈ regular K := by
  simp only [D.row,map_mul,LinearEquiv.mul_apply]
  by_cases e : s i
  · simp only [e,ite_true]
    exact D.regular_entry g _ i
  simp only [e,Bool.false_eq_true,ite_false]
  exact constant _

theorem generic (g : G) :
    ∀ᶠ u in (cofinite : Filter Kˣ), D.Good (g * τ u * g⁻¹) := by
  classical
  let := Module.Finite.of_basis D.b
  apply eventually_all.mpr
  intro s
  have reg : (fun u => LinearMap.det (D.rows (g * τ u * g⁻¹) s)) ∈ regular K := by
    simp_rw [← LinearMap.det_toMatrix D.b]
    apply regular_det
    intro i j
    simp only [LinearMap.toMatrix_apply]
    exact D.regular_row g s i j
  have ne : LinearMap.det (D.rows (g * τ 1 * g⁻¹) s) ≠ 0 := by
    simp [D.rows_one]
  filter_upwards [generic_ne reg ne] with u hu
  have inj : Function.Injective (D.rows (g * τ u * g⁻¹) s) := by
    rw [← LinearMap.ker_eq_bot]
    exact of_not_not (hu ∘ LinearMap.det_eq_zero_iff_ker_ne_bot.mpr)
  exact ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩

include D in
theorem generation [CharZero K] [IsUltrametricDist K] (normal : CentralOrFull G) :
    Nonempty (RootGroups τ) := by
  have : Infinite Kˣ := by
    let f := fun n : ℕ => Units.mk0 (n.succ:K) (by exact_mod_cast (Nat.succ_ne_zero n))
    exact Infinite.of_injective f (fun _ _ eq =>
      Nat.succ_injective (Nat.cast_injective (R := K) (congrArg Units.val eq)))
  apply of_generic τ normal
  intro g
  filter_upwards [D.generic g,D.opposite.generic g] with u h k
  apply D.good_mem h
  rw [mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc,← map_inv]
  exact k

end Grading
end WeightGroups
end
end ACSP.Detection
