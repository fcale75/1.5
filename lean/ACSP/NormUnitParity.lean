import ACSP.NormRayIndex

/-! # At an odd nonsplit place where d is a unit, norms have even valuation -/
namespace ACSP.QuadraticForms
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses FiniteIdeles Filter Hecke
open scoped NumberField.AdeleRing Classical
variable {F : Type} [Field F] [NumberField F] {d : F}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]ˣ
local notation "E" => QuadraticAlgebra F d 0
local notation "K" v:max => HeightOneSpectrum.adicCompletion F v
local notation "ιv" v:max => algebraMap F (HeightOneSpectrum.adicCompletion F v)
variable {S : Set (HeightOneSpectrum (𝓞 F))} {q : HeightOneSpectrum (𝓞 F)}

open IsUltrametricDist LocalQuaternion LocalGroups

theorem norm_binary_unit {L : Type} [NormedField L] [IsUltrametricDist L]
    [CompleteSpace L] {a : L} (two : ‖(2 : L)‖ = 1) (unit : ‖a‖ = 1)
    (ns : ¬ IsSquare a) (r s : L) : SquareSize (r^2 - a*s^2) := by
  by_cases eq : ‖r^2‖ = ‖a*s^2‖
  · refine ⟨r,?_⟩
    rw [← norm_pow]
    apply le_antisymm
    · rw [sub_eq_add_neg]
      apply (norm_add_le_max _ _).trans
      rw [norm_neg,eq,max_self]
    by_contra! lt
    have small : ‖r^2 - a*s^2‖ < ‖2*r‖^2 := by
      rwa [norm_mul,two,one_mul,← norm_pow]
    obtain ⟨x,hx⟩ := OddDivision.large_trace small
    have nz : s ≠ 0 := by
      intro z
      rw [z,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at lt
      exact lt_irrefl _ lt
    apply ns
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨(r-x)/s,?_⟩
    rw [div_pow,eq_div_iff (pow_ne_zero _ nz)]
    linear_combination hx
  unfold SquareSize
  have ne : ‖r ^ 2‖ ≠ ‖-(a*s^2)‖ := by rwa [norm_neg]
  rw [sub_eq_add_neg,norm_add_eq_max_of_norm_ne_norm ne,norm_neg,
    norm_mul,unit,one_mul,norm_pow,norm_pow]
  rcases le_total (‖r‖ ^ 2) (‖s‖ ^ 2) with le|le
  · exact ⟨s,max_eq_right le⟩
  exact ⟨r,max_eq_left le⟩

attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero

theorem unit_outside {x : F} (nz : x ≠ 0) :
    ∀ᶠ v : Pl in cofinite, ‖(ιv v) x‖ = 1 := by
  filter_upwards [support ((data F).δ (Units.mk0 x nz))] with v hv
  rw [Valued.toNormedField.norm_eq_one_iff]
  have h := coe_val v ((data F).δ (Units.mk0 x nz))
  rw [hv,WithZero.coe_one] at h
  exact h.symm

theorem binary_even_outside {x : Ad} (two : ‖(2 : K q)‖ = 1)
    (unit : ‖(ιv q) d‖ = 1) (ns : ¬ IsSquare ((ιv q) d))
    (norm : component q x ∈ binaryGroup ((ιv q) d)) :
    ∃ u : (K q)ˣ, val q x = val q (atOnePlace q u)^2 := by
  obtain ⟨r,s,h⟩ := (binary_mem _ _).mp norm
  obtain ⟨k,hk⟩ := norm_binary_unit two unit ns r s
  rw [h] at hk
  have nz : k ≠ 0 := by
    intro z
    rw [z,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hk
    exact (component q x).ne_zero (norm_eq_zero.mp hk)
  let u := Units.mk0 k nz
  have e : ‖(component q x).val‖ = ‖(component q (atOnePlace q u)).val^2‖ := by
    rw [atOnePlace_same,norm_pow]
    exact hk
  refine ⟨u,WithZero.coe_injective ?_⟩
  rw [← map_pow,coe_val,coe_val,← component_val,← component_val,map_pow,Units.val_pow_eq_pow_val]
  exact le_antisymm (Valued.toNormedField.norm_le_iff.mp e.le)
    (Valued.toNormedField.norm_le_iff.mp e.ge)

end
end ACSP.QuadraticForms
