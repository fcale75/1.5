import ACSP.QuadraticSwap

/-! # The norm of an integer of the fixed field is an integer of the base field -/
namespace ACSP.TwoLines
open NumberField IsDedekindDomain HeightOneSpectrum Auxiliary Arithmetic FiniteIdeles
noncomputable section
variable {F : Type} [Field F] [NumberField F] {ε : Quadratic (Galois F)}
    {C : FrobeniusPlaces F} {v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "E" => IntermediateField.fixedField ε.ker
local notation "K" => v.adicCompletion F
local notation "Ω" => AlgebraicClosure (v.adicCompletion F)


namespace Quadratic

theorem norm_integer {g : Galois F} (outside : ε g ≠ 1)
    {σ : (E) ≃+* (E)} (act : ∀ x, (σ x).val = g x.val) (x : 𝓞 (E)) :
    ∃ b : 𝓞 F, algebraMap (𝓞 F) (𝓞 (E)) b = x * RingOfIntegers.mapRingEquiv σ x := by
  let y := (x : (E))
  have fix (u : Galois F) (hu : ε u = 1) (a : E) : u a.val = a.val :=
    (IntermediateField.mem_fixedField_iff _ _).mp a.property u hu
  have norm : y.val * (σ y).val ∈ Set.range (algebraMap F (AlgebraicClosure F)) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro u
    rw [map_mul]
    by_cases h : ε u = 1
    · rw [fix u h,fix u h]
    have first : u y.val = g y.val := by
      have e := fix (g⁻¹*u) (by rw [map_mul,map_inv,quadratic_eq h outside,inv_mul_cancel]) y
      simpa only [← AlgEquiv.mul_apply,mul_inv_cancel_left] using congrArg g e
    have second := fix (u*g) (by rw [map_mul]; exact quadratic_mul h outside) y
    rw [act,first,← AlgEquiv.mul_apply,second,mul_comm]
  obtain ⟨a,ha⟩ := norm
  have eq : algebraMap F (E) a = y * σ y := Subtype.ext ha
  have integral : IsIntegral ℤ a := by
    apply IsIntegral.tower_bot (algebraMap F (E)).injective
    rw [eq]
    exact RingOfIntegers.isIntegral_coe (x * RingOfIntegers.mapRingEquiv σ x)
  let b : 𝓞 F := ⟨a,integral⟩
  exact ⟨b,Subtype.ext eq⟩

end Quadratic
end
end ACSP.TwoLines
