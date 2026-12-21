import ACSP.UnitWeightedSum

/-! # Summing the differences over the finite ideal class group -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

open scoped nonZeroDivisors
local notation "A₀" => (Ideal (𝓞 K))⁰

local notation "Cl" => ClassGroup (𝓞 K)

def representative (C : Cl) : A₀ := (ClassGroup.mk0_surjective C⁻¹).choose

theorem classPart_total {f : Ideal (𝓞 K) → ℂ} (zero : f ⊥ = 0) (I : Idl) :
    ∑ C : Cl, classPart (representative C) f I = f I := by
  by_cases ne : I = ⊥
  · simp [ne,zero,classPart]
  let J : A₀ := ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr ne⟩
  have test (C : Cl) : Submodule.IsPrincipal ((representative C).val * I) ↔
      C = ClassGroup.mk0 J := by
    change Submodule.IsPrincipal (↑(representative C * J) : Idl) ↔ _
    have h : ClassGroup.mk0 (representative C) = C⁻¹ := (ClassGroup.mk0_surjective C⁻¹).choose_spec
    rw [← ClassGroup.mk0_eq_one_iff (representative C * J).property]
    change ClassGroup.mk0 (representative C * J) = 1 ↔ _
    rw [map_mul,h,inv_mul_eq_one]
  simp [classPart,test]

theorem classPart_tsum {f : Ideal (𝓞 K) → ℂ} (hf : Summable f) (zero : f ⊥ = 0) :
    ∑ C : Cl, (∑' I, classPart (representative C) f I) = ∑' I, f I := by
  rw [← Summable.tsum_finsetSum (f := fun C => classPart (representative C) f)
    (fun C _ => classPart_summable hf _)]
  exact tsum_congr (classPart_total zero)

def classDifference (A : A₀) (χ : Idl →* ℂ) (J : Idl) (s : ℝ) :=
  ∑' I, classPart A (differenceTerm χ J s) I

theorem difference_bot (χ : Idl →* ℂ) (J : Idl) {s : ℝ} (hs : 1 < s) :
    differenceTerm χ J s ⊥ = 0 := by
  simp [differenceTerm,idealTerm,mass,
    Real.zero_rpow (show -s ≠ 0 by linarith)]

theorem classDifference_eq (W : UnitWeight K) (A : A₀) {χ : Ideal (𝓞 K) →* ℂ}
    (hz : ∀ I, ‖χ I‖ ≤ 1) (J : Idl) {s : ℝ} (hs : 1 < s) :
    classDifference A χ J s = ∑' x, W.term A (differenceTerm χ J s) x :=
  (W.sum A (differenceTerm_sum hz J hs) (difference_bot χ J hs)).tsum_eq.symm

theorem difference_limit {χ : Ideal (𝓞 K) →* ℂ} (hz : ∀ I, ‖χ I‖ ≤ 1) (J : Idl)
    (h : ∀ C : Cl, ∃ z : ℂ, Tendsto (classDifference (representative C) χ J)
      (𝓝[>] 1) (𝓝 z)) :
    ∃ z : ℂ, Tendsto (differenceSum χ J) (𝓝[>] 1) (𝓝 z) := by
  choose z lim using h
  refine ⟨∑ C, z C, (tendsto_finsetSum Finset.univ (fun C _ => lim C)).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact classPart_tsum (differenceTerm_sum hz J hs) (difference_bot χ J hs)


open Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.AtOdd

/-- The remaining assertion is about one ideal A at a time. It is
enough to handle J above a rational prime larger than a bound depending
on A and the character. -/
def ClassLimits : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (χ : DirichletCharacter ℂ p), χ ≠ 1 → ∀ A : (Ideal (𝓞 K))⁰,
    ∃ b : ℕ, ∀ v : HeightOneSpectrum (𝓞 K), b < below v →
      ∃ z : ℂ, Tendsto (classDifference A (normChar K χ) v.asIdeal) (𝓝[>] 1) (𝓝 z)

theorem ClassLimits.finiteLimits (h : ClassLimits) : FiniteLimits := by
  intro F _ _ p hp irr χ ne
  choose b lim using fun C : ClassGroup (𝓞 F) => h F p χ ne (representative C)
  obtain ⟨m,hm⟩ := (Set.finite_range b).exists_le
  obtain ⟨v,gt,value⟩ := norm_character_prime irr χ ne m
  have e : normChar F χ v.asIdeal ≠ 1 := by
    rw [normChar,ite_eq_right ne]
    exact value
  obtain ⟨z,hz⟩ := difference_limit (normChar_bound F χ) v.asIdeal
    (fun C => lim C v ((hm _ ⟨C,rfl⟩).trans_lt gt))
  exact ⟨_, limit_of_difference (normChar_bound F χ) v.ne_bot e hz⟩
end
end ACSP.PrimeSeries
