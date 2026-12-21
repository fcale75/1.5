import ACSP.RayIdealCharacter

/-! # The fixed absolute value of a generator at a prime of the modulus -/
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

namespace Ray

def element (x : 𝓞 K) (nx : x ≠ 0) : Kˣ := Units.mk0 (x:K) (by simpa using nx)

theorem element_val (A : A₀) (v : Pl) {x : 𝓞 K} (hx : x ∈ A.val) (nx : x ≠ 0) :
    (val v ((data K).δ (element x nx))).toAdd =
      -(exponentAt v A.val + exponentAt v (idealOf A x)) := by
  have hi : idealOf A x ≠ 0 := fun e => nx (Ideal.span_singleton_eq_bot.mp
    ((idealOf_mul A hx).symm.trans (by rw [e,mul_zero]; rfl)))
  rw [← exponent_mul v (nonZeroDivisors.ne_zero A.property) hi,idealOf_mul A hx,
    exponent_span v nx,neg_neg]
  exact congrArg Multiplicative.toAdd (agrees v _)

theorem element_norm_iff (A : A₀) (v : Pl) {x z : 𝓞 K}
    (hx : x ∈ A.val) (nx : x ≠ 0) (hz : z ∈ A.val) (nz : z ≠ 0) :
    ‖(ιᵥ v) (x:K)‖ = ‖(ιᵥ v) (z:K)‖ ↔
      exponentAt v (idealOf A x) = exponentAt v (idealOf A z) := by
  have eq : ‖(ιᵥ v) (x:K)‖ = ‖(ιᵥ v) (z:K)‖ ↔
      Valued.v ((ιᵥ v) (x:K)) = Valued.v ((ιᵥ v) (z:K)) := by
    rw [le_antisymm_iff,le_antisymm_iff (a := Valued.v ((ιᵥ v) (x:K))),
      Valued.toNormedField.norm_le_iff,Valued.toNormedField.norm_le_iff]
  rw [eq]
  change Valued.v (((data K).δ (element x nx)).val v) =
    Valued.v (((data K).δ (element z nz)).val v) ↔ _
  rw [← coe_val,← coe_val,WithZero.coe_inj,← Multiplicative.toAdd.injective.eq_iff,
    element_val A v hx nx,element_val A v hz nz,neg_inj,add_right_inj]

theorem local_size (A : A₀) {v : Pl} (hv : v ∈ S) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : 𝓞 K, x ∈ A.val → x ≠ 0 → Away S (idealOf A x) →
      ‖(ιᵥ v) (x:K)‖ = c := by
  by_cases h : ∃ z : 𝓞 K, z ∈ A.val ∧ z ≠ 0 ∧ Away S (idealOf A z)
  · obtain ⟨z,hz,nz,az⟩ := h
    refine ⟨‖(ιᵥ v) (z:K)‖,norm_pos_iff.mpr ((map_ne_zero _).mpr (by simpa using nz)),
      fun x hx nx ax => ?_⟩
    exact (element_norm_iff A v hx nx hz nz).mpr ((ax.2 _ hv).trans (az.2 _ hv).symm)
  exact ⟨1,one_pos,fun x hx nx ax => (h ⟨x,hx,nx,ax⟩).elim⟩

end Ray

end
end ACSP.PrimeSeries
