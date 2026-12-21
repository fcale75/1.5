import ACSP.RationalPrimePlace
import ACSP.LocalCyclotomicUnits
import ACSP.IdeleProduct

/-! # The local cyclotomic character in the units of the completion -/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain HeightOneSpectrum Filter Topology Hermitian
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero LocalInertia.closureNorm
  LocalInertia.ultra
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]
namespace RationalPlace
variable [IsTotallyReal F] [Subsingleton (F →+* ℝ)] (v : HeightOneSpectrum (𝓞 F))
local notation "Kᵥ" => v.adicCompletion F
attribute [local instance] fact
local notation "Qᵥ" => ℚ_[prime v]
local notation "Zᵥ" => ℤ_[prime v]


theorem maps_small {K L : Type} [NormedField K] [NormedField L] (e : K ≃+* L)
    (ct : Continuous e) {x : K} (h : ‖x‖ < 1) : ‖e x‖ < 1 := by
  have lim := (ct.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h)
  rw [map_zero] at lim
  obtain ⟨n,hn⟩ := (lim.eventually (Metric.ball_mem_nhds _ zero_lt_one)).exists
  rw [Function.comp_apply,dist_zero_right,map_pow,norm_pow] at hn
  exact lt_of_not_ge fun ge => hn.not_ge (one_le_pow₀ ge)

theorem maps_integral {K L : Type} [NormedField K] [NormedField L] (e : K ≃+* L)
    (ct : Continuous e.symm) {x : K} (h : ‖x‖ ≤ 1) : ‖e x‖ ≤ 1 := by
  by_contra! big
  have inv : ‖(e x)⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ big
  have a := maps_small e.symm ct inv
  rw [map_inv₀,RingEquiv.symm_apply_apply,norm_inv] at a
  have pos : 0 < ‖x‖ := norm_pos_iff.mpr (fun ex => by rw [ex,map_zero,norm_zero] at big; exact (not_lt_of_ge zero_le_one) big)
  exact a.not_ge ((one_le_inv₀ pos).mpr h)

def chart : Kᵥ ≃+* Qᵥ := (padic v).choose
theorem forward : Continuous (chart v) := (padic v).choose_spec.1
theorem backward : Continuous (chart v).symm := (padic v).choose_spec.2

theorem uniform (x : Kᵥ) (h : ‖x‖ < 1) : ‖x‖ ≤ ‖(prime v : Kᵥ)‖ := by
  have pos := norm_pos_iff.mpr (Nat.cast_ne_zero (R := Kᵥ) |>.mpr (is_prime v).ne_zero)
  have a : ‖chart v (x / prime v)‖ ≤ 1 := by
    rw [map_div₀,map_natCast,norm_div,div_le_one
      (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (is_prime v).ne_zero))]
    exact LocalInertia.small_value (maps_small _ (forward v) h)
  have b := maps_integral (chart v).symm (forward v) a
  rwa [RingEquiv.symm_apply_apply,norm_div,div_le_one pos] at b

def unitMap : (Zᵥ)ˣ →* (Kᵥ)ˣ :=
  Units.map ((chart v).symm.toRingHom.comp PadicInt.Coe.ringHom).toMonoidHom

theorem unit_continuous : Continuous (unitMap v) :=
  by
    have c : Continuous (fun u : (Zᵥ)ˣ => u.val) := Units.continuous_val
    have d : Continuous (fun a : Zᵥ => (a : Qᵥ)) := continuous_subtype_val
    exact Units.isEmbedding_val₀.isInducing.continuous_iff.mpr
      ((backward v).comp (d.comp c))

theorem component_unit (u : (Zᵥ)ˣ) :
    (unitMap v u).val ∈ v.adicCompletionIntegers F :=
  Valued.toNormedField.norm_le_one_iff.mp (maps_integral (chart v).symm (forward v) u.val.property)

theorem unit_image (u : (Zᵥ)ˣ) : unitMap v u ∈ localUnits v :=
  ⟨component_unit v u,show ((unitMap v u)⁻¹).val ∈ v.adicCompletionIntegers F from
    by rw [← map_inv]; exact component_unit v u⁻¹⟩

theorem unit_surj (u : (Kᵥ)ˣ) (h : u ∈ localUnits v) : ∃ a, unitMap v a = u := by
  let x : Zᵥ := ⟨chart v u.val,maps_integral _ (backward v)
    (Valued.toNormedField.norm_le_one_iff.mpr h.1)⟩
  let y : Zᵥ := ⟨chart v (u⁻¹).val,maps_integral _ (backward v)
    (Valued.toNormedField.norm_le_one_iff.mpr h.2)⟩
  have inv : x*y = 1 := by
    apply Subtype.ext
    change chart v u.val * chart v (u⁻¹).val = 1
    rw [← map_mul,Units.mul_inv,map_one]
  exact ⟨⟨x,y,inv,(mul_comm _ _).trans inv⟩,Units.ext ((chart v).symm_apply_apply _)⟩

end RationalPlace
end
end ACSP.FiniteIdeles
