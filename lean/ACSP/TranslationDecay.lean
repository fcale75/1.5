import ACSP.NormDifference

/-! # An estimate of order one over the height to the degree plus one suffices -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

open scoped nonZeroDivisors
local notation "A₀" => (Ideal (𝓞 K))⁰

local notation "d" => Module.finrank ℚ K

theorem mass_le_one {s : ℝ} (hs : 1 < s) (I : Idl) : mass s I ≤ 1 := by
  unfold mass
  rcases Nat.eq_zero_or_pos I.absNorm with e|e
  · simp [e,Real.zero_rpow (show -s ≠ 0 by linarith)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast e : (1:ℝ) ≤ I.absNorm)
    (by linarith)

namespace UnitWeight
variable (W : UnitWeight K) (A : (Ideal (𝓞 K))⁰) {χ : Ideal (𝓞 K) →* ℂ}

theorem val_le_one {x : 𝓞 K} (ne : x ≠ 0) : W.val x ≤ 1 := by
  have h := W.total x ne
  simpa using (h.summable.le_tsum 1 (fun u _ => W.pos _)).trans_eq h.tsum_eq

theorem lattice_le (hz : ∀ I, ‖χ I‖ ≤ 1) {s : ℝ} (hs : 1 < s) (x : 𝓞 K) :
    ‖W.lattice A χ s x‖ ≤ 1 := by
  by_cases ne : x = 0
  · subst x
    rw [lattice,term,idealOf_zero]
    simp [idealTerm,mass,Real.zero_rpow (show -s ≠ 0 by linarith)]
  rw [lattice,term,idealTerm,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (W.pos _),abs_of_nonneg (mass_nonneg _ _)]
  refine (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (mass_nonneg _ _))
    (W.val_le_one ne)).trans ?_
  exact (mul_le_of_le_one_left (mass_nonneg _ _) (hz _)).trans (mass_le_one hs _)

theorem controlled_of_decay (hz : ∀ I, ‖χ I‖ ≤ 1) (y : 𝓞 K) (B : ℝ)
    (decay : ∀ᶠ x : 𝓞 K in cofinite, ∀ s : ℝ, 1 < s → s < 2 →
      ‖W.lattice A χ s (x+y) - W.lattice A χ s x‖ * height x ^ (d+1) ≤ B) :
    W.Controlled A χ y := by
  let ok := fun x : 𝓞 K => 0 < height x ∧ ∀ s : ℝ, 1 < s → s < 2 →
    ‖W.lattice A χ s (x+y) - W.lattice A χ s x‖ * height x ^ (d+1) ≤ B
  have ev : ∀ᶠ x in cofinite, ok x := (height_large K 0).and decay
  let M := fun x : 𝓞 K => if ok x then B * (height x ^ (d+1))⁻¹ else 2
  refine ⟨M,?_,fun s hs ht x => ?_⟩
  · apply Summable.of_norm_bounded_eventually ((height_summable K).mul_left |B|)
    filter_upwards [ev] with x hx
    have h : 0 < height x := hx.1
    simp [M,hx,Real.norm_eq_abs,abs_of_pos h]
  unfold M
  split
  · next h =>
      rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos h.1 _)]
      exact h.2 s hs ht
  exact (norm_sub_le _ _).trans (by
    linarith [W.lattice_le A hz hs (x+y),W.lattice_le A hz hs x])

end UnitWeight

end
end ACSP.PrimeSeries
