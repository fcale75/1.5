import ACSP.WeightExpansion
import ACSP.WeightAction

/-! # Distinct powers of a scalar give independent functions -/
namespace ACSP.Detection.WeightGroups
open Polynomial Filter Module
noncomputable section
variable {K V : Type} [NontriviallyNormedField K] [AddCommGroup V] [Module K V]

variable [FiniteDimensional K V]


def monomial (K : Type) [NontriviallyNormedField K] (i : ℤ) : Kˣ →* K where
  toFun u := (u:K)^i
  map_one' := by simp
  map_mul' u v := by rw [Units.val_mul,mul_zpow]

theorem independent : LinearIndependent K (fun i : ℤ => fun u : Kˣ => (u:K)^i) := by
  apply (linearIndependent_monoidHom Kˣ K).comp (monomial K)
  intro i j eq
  obtain ⟨a,pos,lt⟩ := NormedField.exists_norm_lt_one K
  let u := Units.mk0 a (norm_pos_iff.mp pos)
  have h : a^i = a^j := DFunLike.congr_fun eq u
  have e := congrArg norm h
  rw [norm_zpow,norm_zpow] at e
  exact zpow_right_injective₀ pos lt.ne e

theorem coefficients {s : Finset ℤ} {c d : ℤ → V}
    (eq : ∀ u : Kˣ, ∑ i ∈ s, (u:K)^i • c i = ∑ i ∈ s, (u:K)^i • d i)
    {i : ℤ} (hi : i ∈ s) : c i = d i := by
  let b := Module.finBasis K V
  apply b.ext_elem
  intro j
  let l := b.coord j
  have e : ∑ m ∈ s, (l (c m)-l (d m)) • (fun u : Kˣ => (u:K)^m) = 0 := by
    funext u
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
      sub_mul,Finset.sum_sub_distrib,sub_eq_zero]
    have h := congrArg l (eq u)
    simp only [map_sum,map_smul,smul_eq_mul] at h
    simpa only [mul_comm] using h
  change l (c i) = l (d i)
  exact sub_eq_zero.mp ((linearIndependent_iff'.mp (independent (K := K))) s
    (fun m => l (c m) - l (d m)) e i hi)

variable (A : Kˣ →* V ≃ₗ[K] V)

theorem eigenvectors {x : V} {s : Finset ℤ} {c : ℤ → V}
    (eq : ∀ u : Kˣ, A u x = ∑ i ∈ s, (u:K)^i • c i)
    {i : ℤ} (hi : i ∈ s) (t : Kˣ) : A t (c i) = (t:K)^i • c i := by
  apply coefficients (K := K) (c := fun m => A t (c m)) (d := fun m => (t:K)^m • c m) _ hi
  intro u
  have e := eq (u*t)
  rw [mul_comm u t,map_mul,LinearEquiv.mul_apply,eq] at e
  simp only [map_sum,map_smul,Units.val_mul,mul_zpow] at e
  simpa only [smul_smul,mul_comm] using e

end
end ACSP.Detection.WeightGroups
