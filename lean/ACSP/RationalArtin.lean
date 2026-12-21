import ACSP.CyclotomicIdele

/-! # Finite order reciprocity over the rational field via the cyclotomic character -/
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


variable (P : FrobeniusPlaces F)

theorem inertia_image :
    (cyclotomic F) '' (P.inertiaGroup v : Set (Galois F)) =
      {z | Supported v z ∧ z ∈ (integral F).units} := by
  ext z
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨inertia_support v P g hg,integral_character g⟩
  rintro ⟨sup,int⟩
  have hu : component v z ∈ localUnits v := ⟨int.1 v,int.2 v⟩
  obtain ⟨g,hg,eq⟩ := inertia_onto v P _ hu
  refine ⟨g,hg,Units.ext ?_⟩
  apply RestrictedProduct.ext
  intro w
  by_cases e : w = v
  · subst w
    exact congrArg Units.val eq
  exact (inertia_support v P g hg w e).trans (sup w e).symm

def generator : Fˣ := Units.mk0 (prime v : F) (Nat.cast_ne_zero.mpr (is_prime v).ne_zero)

omit [IsTotallyReal F] [Subsingleton (F →+* ℝ)] in
theorem generator_component (w : Pl) :
    (component w ((data F).δ (generator v))).val = (prime v : w.adicCompletion F) := by
  change algebraMap F (w.adicCompletion F) (prime v : F) = _
  rw [map_natCast]

theorem frobenius_uniformizer (ar : P.arithmetic) :
    Uniformizer v ((data F).δ (generator v) * (cyclotomic F (P.frob v))⁻¹) := by
  constructor
  · intro w ne
    have diff : prime v ≠ prime w := fun e => ne (unique w v (by rw [← e]; exact mem v))
    have eq : component w ((data F).δ (generator v)) = component w (cyclotomic F (P.frob v)) := by
      apply Units.ext
      rw [generator_component,evaluation]
      change _ = (chart w).symm
        (((LocalInertia.powerCharacter F (prime w) (P.frob v)).val : ℤ_[prime w]) : ℚ_[prime w])
      rw [on_frob v P diff ar,norm,PadicInt.coe_natCast,map_natCast]
    rw [← component_val,map_mul,map_inv,eq,mul_inv_cancel,Units.val_one]
  rw [← coe_val,map_mul,map_inv,(units_iff _).mp (integral_character _) v,inv_one,
    mul_one,coe_val,← component_val,generator_component,value]

/-- The inverse is dictated by the arithmetic Frobenius convention. -/
theorem reciprocity (ar : P.arithmetic) : ClassFieldTheory P := by
  intro A _ χ _ lc principal
  let η := χ.comp (invMonoidHom.comp (cyclotomic F))
  refine ⟨η,lc.comp_continuous (continuous_character F).inv,?_,?_⟩
  · intro w
    rw [← inertia_image w P]
    ext a
    constructor
    · rintro ⟨g,hg,rfl⟩
      refine ⟨cyclotomic F g⁻¹,⟨g⁻¹,(P.inertiaGroup w).inv_mem hg,rfl⟩,?_⟩
      rw [map_inv]
      rfl
    rintro ⟨_,⟨g,hg,rfl⟩,rfl⟩
    refine ⟨g⁻¹,(P.inertiaGroup w).inv_mem hg,?_⟩
    change χ ((cyclotomic F g⁻¹)⁻¹) = _
    rw [map_inv (cyclotomic F),inv_inv]
  intro w
  refine ⟨_,frobenius_uniformizer w P ar,?_⟩
  have pos (σ : F →+* ℝ) : 0 < σ (generator w).val := by
    rw [generator,Units.val_mk0,map_natCast]
    exact Nat.cast_pos.mpr (is_prime w).pos
  rw [map_mul,principal _ pos,one_mul]
  rfl

end RationalPlace
end
end ACSP.FiniteIdeles
