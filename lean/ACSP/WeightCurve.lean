import ACSP.WeightAction

/-! # Strictly increasing weights give contracting curves -/
namespace ACSP.Detection
open Module Filter Topology IsUltrametricDist
noncomputable section
variable {G K : Type} [Group G] [TopologicalSpace G] [NontriviallyNormedField K]
    {τ : Kˣ →* G}

namespace WeightGroups

variable {I V : Type} [NormedAddCommGroup V] [NormedSpace K V]

namespace Grading
variable (D : Grading τ I V)


open scoped Classical

def raises (g : G) : Prop :=
  ∀ i j, D.w i ≤ D.w j → D.coord i (D.act g (D.b j) - D.b j) = 0

def orbit (τ : Kˣ →* G) (g : G) (a : K) : G :=
  if h : a ≠ 0 then τ (Units.mk0 a h) * g * (τ (Units.mk0 a h))⁻¹ else 1

omit [TopologicalSpace G] in
theorem orbit_zero (g : G) : orbit τ g 0 = 1 := by simp [orbit]
omit [TopologicalSpace G] in
theorem orbit_unit (g : G) (u : Kˣ) : orbit τ g u = τ u * g * (τ u)⁻¹ := by
  simp [orbit,u.ne_zero]

omit [TopologicalSpace G] in
theorem orbit_scale (g : G) (a : K) (u : Kˣ) :
    τ u * orbit τ g a * (τ u)⁻¹ = orbit τ g ((u:K)^(1:ℤ)*a) := by
  rw [zpow_one]
  by_cases h : a = 0
  · simp [h,orbit_zero]
  let v := Units.mk0 a h
  change τ u * orbit τ g v * (τ u)⁻¹ = orbit τ g (u*v : Kˣ)
  rw [orbit_unit,orbit_unit,map_mul]
  group

theorem conjugate_entry (g : G) (u : Kˣ) (i j : I) :
    D.coord i (D.act (orbit τ g u) (D.b j) - D.b j) =
      (u:K)^(D.w i-D.w j) * D.coord i (D.act g (D.b j) - D.b j) := by
  have eq : D.act (orbit τ g u) (D.b j) - D.b j =
      ((u:K)^D.w j)⁻¹ • D.act (τ u) (D.act g (D.b j) - D.b j) := by
    rw [orbit_unit,← map_inv,map_mul,map_mul,LinearEquiv.mul_apply,LinearEquiv.mul_apply,
      D.eigen,Units.val_inv_eq_inv_val,inv_zpow,map_smul,map_smul,map_sub,
      D.eigen,smul_sub,inv_smul_smul₀ (zpow_ne_zero _ u.ne_zero)]
  rw [eq,map_smul,smul_eq_mul,D.diagonal,zpow_sub₀ u.ne_zero]
  ring

theorem orbit_entry {g : G} (h : D.raises g) (a : K) (i j : I) :
    D.coord i (D.act (orbit τ g a) (D.b j) - D.b j) =
      a^(D.w i-D.w j).toNat * D.coord i (D.act g (D.b j) - D.b j) := by
  by_cases ha : a = 0
  · rw [ha,orbit_zero,map_one]
    change D.coord i (D.b j - D.b j) = _
    rw [sub_self,map_zero]
    rcases le_or_gt (D.w i) (D.w j) with le|lt
    · rw [h i j le,mul_zero]
    rw [zero_pow (by omega : (D.w i-D.w j).toNat ≠ 0),zero_mul]
  refine (D.conjugate_entry g (Units.mk0 a ha) i j).trans ?_
  rcases le_or_gt (D.w i) (D.w j) with le|lt
  · rw [h i j le,mul_zero,mul_zero]
  rw [← zpow_natCast,Int.toNat_of_nonneg (by omega : 0 ≤ D.w i - D.w j)]
  rfl

variable [Fintype I]

theorem continuous_basis {f : K → G}
    (h : ∀ i j, Continuous (fun a => D.coord i (D.act (f a) (D.b j) - D.b j))) :
    Continuous f := by
  have e (j : I) : Continuous (fun a => D.act (f a) (D.b j)) := by
    have ct := continuous_finsetSum (f := fun i a =>
        D.coord i (D.act (f a) (D.b j) - D.b j) • D.b i)
      Finset.univ (fun i _ => (h i j).smul continuous_const)
    simpa only [D.decompose,Pi.add_def,sub_add_cancel] using
      ct.add (continuous_const (y := D.b j))
  apply D.top.continuous_iff.mpr
  apply continuous_pi
  intro v
  change Continuous (fun a => D.act (f a) v)
  rw [← D.decompose v]
  simp only [map_sum,map_smul]
  exact continuous_finsetSum _ fun i _ => continuous_const.smul (e i)

theorem raises_mem {g : G} (h : D.raises g) : g ∈ generated τ := by
  have ct : Continuous (orbit τ g) := by
    apply D.continuous_basis
    intro i j
    simp only [D.orbit_entry h]
    exact (continuous_id.pow _).mul continuous_const
  let z : Curve τ := ⟨orbit τ g,ct,orbit_zero g,1,orbit_scale g⟩
  have e : z.x (1:K) = g := by
    change orbit τ g ((1:Kˣ):K) = _
    rw [orbit_unit,map_one]
    simp
  exact e ▸ on_curve τ z 1

end Grading
end WeightGroups
end
end ACSP.Detection
