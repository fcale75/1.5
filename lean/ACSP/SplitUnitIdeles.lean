import ACSP.SplitUnitPair
import ACSP.RationalLocalUnits
import ACSP.RayPrescription

/-! # The two degree-one groups in the finite ideles -/
namespace ACSP.TwoLines
open NumberField IsDedekindDomain HeightOneSpectrum Auxiliary Arithmetic FiniteIdeles
open Hermitian LocalGroups
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero

variable {E : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]
local notation "Pl" => HeightOneSpectrum (𝓞 E)
local notation "Ad" => 𝔸ᶠ[E]ˣ
local notation "U" => ℤ_[p]ˣ

namespace SplitPlaces
section
variable (τ : E →+* ℚ_[p])
local notation "q" => EmbeddingPrime.place τ
local notation "K" => HeightOneSpectrum.adicCompletion E (EmbeddingPrime.place τ)
local notation "e" => Classical.choose (PrimeTopology.padic τ)

def localMap : U →* (K)ˣ :=
  Units.map ((e).symm.toRingHom.comp PadicInt.Coe.ringHom).toMonoidHom

theorem localMap_continuous : Continuous (localMap τ) := by
  have c : Continuous (fun a : ℤ_[p] => (a : ℚ_[p])) := continuous_subtype_val
  exact Units.isEmbedding_val₀.isInducing.continuous_iff.mpr
    ((PrimeTopology.padic τ).choose_spec.2.1.comp (c.comp Units.continuous_val))

theorem localMap_unit (u : U) : localMap τ u ∈ localUnits q := by
  have h (x : U) : (localMap τ x).val ∈ (q).adicCompletionIntegers E :=
    Valued.toNormedField.norm_le_one_iff.mp (RationalPlace.maps_integral (e).symm
      (PrimeTopology.padic τ).choose_spec.1 x.val.property)
  exact ⟨h u,show ((localMap τ u)⁻¹).val ∈ (q).adicCompletionIntegers E from
    by rw [← map_inv]; exact h u⁻¹⟩

theorem localMap_onto (u : (K)ˣ) (h : u ∈ localUnits q) : ∃ x, localMap τ x = u := by
  have back := (PrimeTopology.padic τ).choose_spec.2.1
  let x : ℤ_[p] := ⟨e u.val,RationalPlace.maps_integral _ back
    (Valued.toNormedField.norm_le_one_iff.mpr h.1)⟩
  let y : ℤ_[p] := ⟨e (u⁻¹).val,RationalPlace.maps_integral _ back
    (Valued.toNormedField.norm_le_one_iff.mpr h.2)⟩
  have inv : x*y = 1 := by
    apply Subtype.ext
    change e u.val * e (u⁻¹).val = 1
    rw [← map_mul,Units.mul_inv,map_one]
  exact ⟨⟨x,y,inv,(mul_comm _ _).trans inv⟩,Units.ext ((e).symm_apply_apply _)⟩

theorem localMap_value {a : Eˣ} {u : U} (eq : (u.val : ℚ_[p]) = τ a.val) :
    localMap τ u = component q ((data E).δ a) := by
  apply Units.ext
  change (e).symm (u.val : ℚ_[p]) = algebraMap E (K) a.val
  rw [eq,← (PrimeTopology.padic τ).choose_spec.2.2, RingEquiv.symm_apply_apply]

def insertUnit : U →* Ad := (atOnePlace q).comp (localMap τ)

theorem insertUnit_continuous : Continuous (insertUnit τ) := by
  let f : U → ∀ v : Pl, (localUnits v : Set (v.adicCompletion E)ˣ) :=
    fun x v => ⟨component v (insertUnit τ x),by
      by_cases eq : v = q
      · subst v
        rw [insertUnit,MonoidHom.comp_apply,atOnePlace_same]
        exact localMap_unit τ x
      rw [insertUnit,MonoidHom.comp_apply,atOnePlace_away _ _ _ eq]
      exact (localUnits v).one_mem⟩
  have ct : Continuous f := by
    apply continuous_pi
    intro v
    apply Continuous.subtype_mk
    by_cases eq : v = q
    · subst v
      simp only [insertUnit,MonoidHom.comp_apply,atOnePlace_same]
      exact localMap_continuous τ
    simp only [insertUnit,MonoidHom.comp_apply,atOnePlace_away _ _ _ eq]
    exact continuous_const
  have g : Continuous (fun x => coordinates E (insertUnit τ x)) :=
    RestrictedProduct.isEmbedding_structureMap.continuous.comp ct
  simpa only [Function.comp_def,MulEquiv.symm_apply_apply] using (assemble_continuous E).comp g

end

variable (P : SplitPlaces E p)
local notation "ψ" => P.φ.comp P.σ.toRingHom

def pairMap : (U × U) →* Ad :=
  ((insertUnit P.φ).comp (MonoidHom.fst _ _)) * ((insertUnit ψ).comp (MonoidHom.snd _ _))

theorem pairMap_continuous : Continuous P.pairMap :=
  ((insertUnit_continuous P.φ).comp continuous_fst).mul
    ((insertUnit_continuous ψ).comp continuous_snd)

theorem pairMap_first (z : U × U) : component P.t (P.pairMap z) = localMap P.φ z.1 := by
  change component P.t (atOnePlace P.t _ * atOnePlace P.t' _) = _
  rw [map_mul,atOnePlace_same,atOnePlace_away _ _ _ P.different_places,mul_one]
  rfl

theorem pairMap_second (z : U × U) : component P.t' (P.pairMap z) = localMap ψ z.2 := by
  change component P.t' (atOnePlace P.t _ * atOnePlace P.t' _) = _
  rw [map_mul,atOnePlace_same,atOnePlace_away _ _ _ P.different_places.symm,one_mul]
  rfl

theorem pairMap_away (z : U × U) (r : Pl) (h : r ≠ P.t) (h' : r ≠ P.t') :
    component r (P.pairMap z) = 1 := by
  change component r (atOnePlace P.t _ * atOnePlace P.t' _) = _
  rw [map_mul,atOnePlace_away _ _ _ h,atOnePlace_away _ _ _ h',one_mul]

end SplitPlaces
end
end ACSP.TwoLines
