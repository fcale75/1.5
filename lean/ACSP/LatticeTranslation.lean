import ACSP.ClassCosetSum

/-! # A summable bound for translates suffices for Frobenius existence -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

open scoped nonZeroDivisors
local notation "A₀" => (Ideal (𝓞 K))⁰

open Arithmetic.FiniteIsometries

namespace UnitWeight
variable (W : UnitWeight K) (A : (Ideal (𝓞 K))⁰) (χ : Ideal (𝓞 K) →* ℂ)

def Controlled (y : 𝓞 K) : Prop :=
  ∃ M : 𝓞 K → ℝ, Summable M ∧ ∀ s : ℝ, 1 < s → s < 2 → ∀ x : 𝓞 K,
    ‖W.lattice A χ s (x+y) - W.lattice A χ s x‖ ≤ M x

theorem lattice_limit (x : 𝓞 K) :
    Tendsto (fun s => W.lattice A χ s x) (𝓝[>] 1) (𝓝 (W.lattice A χ 1 x)) := by
  have h := (Real.continuousAt_const_rpow' (a := ((idealOf A x).absNorm : ℝ))
    (b := -1) (by norm_num)).tendsto.comp
    (show Tendsto (fun s : ℝ => -s) (𝓝[>] 1) (𝓝 (-1)) from
      (show Tendsto (fun s : ℝ => s) (𝓝[>] 1) (𝓝 1) from nhdsWithin_le_nhds).neg)
  exact (h.ofReal.const_mul (χ (idealOf A x))).const_mul (W.val x : ℂ)

theorem paired_limit (J : Idl) (y : 𝓞 K) (h : W.Controlled A χ y) :
    Tendsto (fun s => ∑' x : J, paired J (W.lattice A χ s) y x) (𝓝[>] 1)
      (𝓝 (∑' x : J, paired J (W.lattice A χ 1) y x)) := by
  obtain ⟨M,su,bound⟩ := h
  apply tendsto_tsum_of_dominated_convergence (su.subtype (· ∈ J))
  · exact fun x => (W.lattice_limit A χ (x.val+y)).sub (W.lattice_limit A χ x.val)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (one_lt_two : (1:ℝ) < 2)).filter_mono nhdsWithin_le_nhds]
    with s hs small
  exact fun x => bound s hs small x.val

theorem class_limit (hz : ∀ I, ‖χ I‖ ≤ 1) {m : ℕ} (pos : 0 < m)
    (h : ∀ y : 𝓞 K, (m : 𝓞 K) ∣ y → W.Controlled A χ y)
    (v : Pl) (gt : max m A.val.absNorm < below v) :
    ∃ z : ℂ, Tendsto (classDifference A χ v.asIdeal) (𝓝[>] 1) (𝓝 z) := by
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  obtain ⟨r,hr,div⟩ := cosetChoice v pos ((le_max_left _ _).trans_lt gt)
  have limit := tendsto_finsetSum Finset.univ
    (fun a _ => W.paired_limit A χ v.asIdeal (r a) (h _ (div a)))
  refine ⟨_,limit.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (W.class_coset A χ v hz ((le_max_right _ _).trans_lt gt) r hr hs).symm

end UnitWeight

/-- A statement solely about the lattice of algebraic integers. The
step m may depend on both the ideal and the character. -/
def TranslationBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (χ : DirichletCharacter ℂ p), χ ≠ 1 → ∀ A : (Ideal (𝓞 K))⁰,
    ∃ (W : UnitWeight K) (m : ℕ), 0 < m ∧ ∀ y : 𝓞 K, (m : 𝓞 K) ∣ y →
      W.Controlled A (normChar K χ) y

theorem TranslationBound.classes (h : TranslationBound) : ClassLimits := by
  intro F _ _ p hp χ ne A
  obtain ⟨W,m,pos,bound⟩ := h F p χ ne A
  exact ⟨max m A.val.absNorm,W.class_limit A _ (normChar_bound F χ) pos bound⟩

theorem TranslationBound.progressions (h : TranslationBound) : FiniteIdeles.PrimeProgressions :=
  h.classes.finiteLimits.progressions

end
end ACSP.PrimeSeries
