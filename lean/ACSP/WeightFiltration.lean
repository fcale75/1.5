import ACSP.WeightCurve

/-! # Weight filtrations and the product -/
namespace ACSP.Detection
open Module Filter Topology IsUltrametricDist
noncomputable section
variable {G K : Type} [Group G] [TopologicalSpace G] [NontriviallyNormedField K]
    {τ : Kˣ →* G}

namespace WeightGroups

variable {I V : Type} [NormedAddCommGroup V] [NormedSpace K V]

namespace Grading
variable (D : Grading τ I V)


def fil (n : ℤ) : Submodule K V where
  carrier := {x | ∀ i, n < D.w i → D.coord i x = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := by
    intro x y hx hy i hi
    rw [map_add,hx i hi,hy i hi,add_zero]
  smul_mem' := by
    intro a x hx i hi
    rw [map_smul,hx i hi,smul_zero]

theorem mem_fil {n : ℤ} {x : V} :
    x ∈ D.fil n ↔ ∀ i, n < D.w i → D.coord i x = 0 := Iff.rfl

theorem mono {m n : ℤ} (le : m ≤ n) : D.fil m ≤ D.fil n :=
  fun _ hx i hi => hx i (lt_of_le_of_lt le hi)

theorem basis_mem (i : I) : D.b i ∈ D.fil (D.w i) := by
  classical
  intro j hj
  have ne : i ≠ j := fun e => (ne_of_lt hj) (congrArg D.w e)
  rw [D.coord_basis,ite_eq_right ne]

theorem homogeneous {n : ℤ} {x : V} (e : ∀ u, D.act (τ u) x = (u:K)^n • x) :
    x ∈ D.fil n := by
  intro i hi
  by_contra ne
  obtain ⟨a,pos,lt⟩ := NormedField.exists_norm_lt_one K
  let u := Units.mk0 a (norm_pos_iff.mp pos)
  have eq := D.diagonal u i x
  rw [e,map_smul,smul_eq_mul] at eq
  have norm := congrArg norm (mul_right_cancel₀ ne eq)
  rw [norm_zpow,norm_zpow] at norm
  exact (ne_of_lt hi) (zpow_right_injective₀ pos lt.ne norm)

theorem basis_mul (i j : I) :
    D.mul (D.b i) (D.b j) ∈ D.fil (D.w i+D.w j) := by
  apply D.homogeneous
  intro u
  rw [D.preserve,D.eigen,D.eigen,map_smul D.mul,LinearMap.smul_apply,map_smul,
    smul_smul,zpow_add₀ u.ne_zero]

variable [Fintype I]

theorem sends (f : V →ₗ[K] V) (W : Submodule K V) {n : ℤ}
    (basis : ∀ i, D.w i ≤ n → f (D.b i) ∈ W) {x : V} (hx : x ∈ D.fil n) :
    f x ∈ W := by
  rw [← D.decompose x,map_sum]
  apply W.sum_mem
  intro i _
  rw [map_smul]
  rcases le_or_gt (D.w i) n with le|gt
  · exact W.smul_mem _ (basis i le)
  rw [hx i gt,zero_smul]
  exact W.zero_mem

theorem mul_mem {m n : ℤ} {x y : V} (hx : x ∈ D.fil m) (hy : y ∈ D.fil n) :
    D.mul x y ∈ D.fil (m+n) := by
  refine D.sends (D.mul.flip y) _ (fun i hi => ?_) hx
  exact D.sends (D.mul (D.b i)) _ (fun j hj =>
    D.mono (add_le_add hi hj) (D.basis_mul i j)) hy

end Grading
end WeightGroups
end
end ACSP.Detection
