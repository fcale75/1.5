import ACSP.IdeleSquares
import Mathlib.Topology.Algebra.RestrictedProduct.Units

/-! # The ideles as a restricted product of multiplicative groups -/
namespace ACSP.FiniteIdeles
open Filter Topology RestrictedProduct NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]

def localUnits (v : Pl) : Subgroup (v.adicCompletion F)ˣ :=
  (Submonoid.ofClass (v.adicCompletionIntegers F)).units

theorem local_open (v : Pl) : IsOpen (localUnits v : Set (v.adicCompletion F)ˣ) :=
  ((Valued.isOpen_valuationSubring _).preimage Units.continuous_val).inter
    ((Valued.isOpen_valuationSubring _).preimage (Units.continuous_val.comp continuous_inv))

abbrev Product (F : Type) [Field F] [NumberField F] :=
  RestrictedProduct (fun v : HeightOneSpectrum (𝓞 F) => (v.adicCompletion F)ˣ)
    (fun v => (localUnits v : Set (v.adicCompletion F)ˣ)) cofinite

instance local_open_fact : Fact (∀ v : Pl, IsOpen (localUnits v : Set (v.adicCompletion F)ˣ)) :=
  ⟨local_open⟩

def coordinates (F : Type) [Field F] [NumberField F] : 𝔸ᶠ[F]ˣ ≃* Product F :=
  unitsEquiv (fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
    (B := fun v => v.adicCompletionIntegers F)

theorem coordinates_apply (x : Adˣ) (v : Pl) : coordinates F x v = component v x := rfl

theorem coordinates_continuous (F : Type) [Field F] [NumberField F] :
    Continuous (coordinates F) := by
  let S := ((integral F).units : Set 𝔸ᶠ[F]ˣ)
  have o : (1:𝔸ᶠ[F]ˣ) ∈ S := (integral F).units.one_mem
  apply continuous_of_continuousAt_one
  apply ContinuousWithinAt.continuousAt _ ((open_units F).mem_nhds o)
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ o]
  let f : S → ∀ v : HeightOneSpectrum (𝓞 F), (localUnits v : Set (v.adicCompletion F)ˣ) :=
    fun x v => ⟨component v x.val,⟨x.property.1 v,x.property.2 v⟩⟩
  have ct : Continuous f := by
    apply continuous_pi
    intro v
    have c : Continuous (component v) :=
      Units.isEmbedding_val₀.isInducing.continuous_iff.mpr (eval_continuous v)
    exact (c.comp continuous_subtype_val).subtype_mk _
  exact (isEmbedding_structureMap.continuous.comp ct).continuousAt

theorem assemble_continuous (F : Type) [Field F] [NumberField F] :
    Continuous (coordinates F).symm := by
  have ct : Continuous (Units.val ∘ (coordinates F).symm) :=
    mapAlong_continuous (fun v : HeightOneSpectrum (𝓞 F) => (v.adicCompletion F)ˣ)
      (fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
      (A₁ := fun v => (localUnits v : Set (v.adicCompletion F)ˣ))
      (A₂ := fun v => (v.adicCompletionIntegers F : Set (v.adicCompletion F)))
      (𝓕₁ := cofinite) (𝓕₂ := cofinite) id tendsto_id
      (fun _ => Units.val) (Eventually.of_forall fun _ _ h => h.1)
      (fun _ => Units.continuous_val)
  apply Units.continuous_iff.mpr
  refine ⟨ct,?_⟩
  simp only [← map_inv]
  exact ct.comp continuous_inv

end
end ACSP.FiniteIdeles
