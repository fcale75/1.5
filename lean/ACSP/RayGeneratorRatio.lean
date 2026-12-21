import ACSP.RaySmallTranslate

/-! # Comparison of two generators in the same ideal class -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Hecke QuadraticForms FiniteIdeles SquareClasses
open scoped Classical nonZeroDivisors NumberField.AdeleRing
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)
local notation "Ad" => 𝔸ᶠ[K]ˣ
local notation "A₀" => (Ideal (𝓞 K))⁰
local notation "Kᵥ" v:max => HeightOneSpectrum.adicCompletion K v
local notation "ιᵥ" v:max => algebraMap K (HeightOneSpectrum.adicCompletion K v)
variable {S : Set (HeightOneSpectrum (𝓞 K))} {q : HeightOneSpectrum (𝓞 K)}
open Hermitian Arithmetic.FiniteIsometries
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
local notation "d" => Module.finrank ℚ K
variable {a : K} {χ : 𝔸ᶠ[K]ˣ →* C2}
namespace Ray
variable (R : Ray a S χ)

theorem raw_eq (A : A₀) {x z : 𝓞 K} (hx : x ∈ A.val) (hz : z ∈ A.val)
    (nx : x ≠ 0) (nz : z ≠ 0) (pos : ∀ σ : K →+* ℝ, 0 < σ z / σ x)
    (sq : ∀ v ∈ S, IsSquare ((ιᵥ v) (z:K) / (ιᵥ v) (x:K))) :
    R.raw (idealOf A z) = R.raw (idealOf A x) := by
  obtain ⟨u,hu⟩ := ideal_lift R.fin R.pr (idealOf A x)
  obtain ⟨w,hw⟩ := ideal_lift R.fin R.pr (idealOf A z)
  let b := element z nz / element x nx
  have pb : b ∈ positiveAtComplex a := by
    intro σ _
    rw [show b = _ from rfl,Units.val_div_eq_div_val,map_div₀]
    exact pos σ
  have mem : (w/u) / (data K).δ b ∈ normLevel a S := by
    constructor
    · intro v hv
      rw [map_div,map_div,hu.1 v hv,hw.1 v hv,div_one,one_div]
      apply (binaryGroup _).inv_mem
      apply (binary_mem _ _).mpr
      obtain ⟨r,e⟩ := (isSquare_iff_exists_sq _).mp (sq v hv)
      refine ⟨r,0,?_⟩
      change _ = (ιᵥ v) b.val
      unfold b
      rw [Units.val_div_eq_div_val,map_div₀]
      change _ = (ιᵥ v) (z:K) / (ιᵥ v) (x:K)
      rw [e,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero]
    intro v hv
    unfold b
    rw [map_div,map_div,map_div,map_div,div_eq_one]
    apply Multiplicative.toAdd.injective
    rw [toAdd_div,hw.2 v hv,hu.2 v hv,toAdd_div,element_val A v hz nz,element_val A v hx nx]
    abel
  have hb : χ ((data K).δ b) = 1 :=
    R.ker ((le_sup_left : (positiveAtComplex a).map (data K).δ ≤ normRay a S) ⟨b,pb,rfl⟩)
  have e : χ ((w/u) / (data K).δ b) = 1 :=
    R.ker ((le_sup_right : normLevel a S ≤ normRay a S) mem)
  rw [map_div,hb,div_one,map_div,div_eq_one] at e
  rw [R.at_lift hw,R.at_lift hu,e]

theorem coeff_eq (A : A₀) {x z : 𝓞 K} (hx : x ∈ A.val) (hz : z ∈ A.val)
    (nx : x ≠ 0) (nz : z ≠ 0) (pos : ∀ σ : K →+* ℝ, 0 < σ z / σ x)
    (ax : Away S (idealOf A x))
    (same : ∀ v ∈ S, ‖(ιᵥ v) (z:K)‖ = ‖(ιᵥ v) (x:K)‖ ∧
      IsSquare ((ιᵥ v) (z:K) / (ιᵥ v) (x:K))) :
    R.coeff (idealOf A z) = R.coeff (idealOf A x) := by
  have az : Away S (idealOf A z) := by
    refine ⟨fun e => nz (Ideal.span_singleton_eq_bot.mp
      ((idealOf_mul A hz).symm.trans (by rw [e,mul_zero]; rfl))),fun v hv => ?_⟩
    exact ((element_norm_iff A v hz nz hx nx).mp (same v hv).1).trans (ax.2 v hv)
  have e := R.raw_eq A hx hz nx nz pos (fun v hv => (same v hv).2)
  simp only [coeff,MonoidHom.coe_mk,OneHom.coe_mk,ite_eq_left az,ite_eq_left ax,e]

end Ray

end
end ACSP.PrimeSeries
