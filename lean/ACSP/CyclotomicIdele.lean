import ACSP.RationalLocalUnits
import ACSP.CyclotomicAtPlaces

/-! # The idèle of all cyclotomic characters -/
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


def atPrime : Galois F →* (Kᵥ)ˣ :=
  (unitMap v).comp (LocalInertia.powerCharacter F (prime v))

theorem atPrime_continuous : Continuous (atPrime v) :=
  (unit_continuous v).comp LocalInertia.power_continuous

theorem atPrime_unit (g : Galois F) : atPrime v g ∈ localUnits v :=
  unit_image v _

def assembled (F : Type) [Field F] [NumberField F] [IsTotallyReal F] [Subsingleton (F →+* ℝ)] :
    Galois F →* Product F where
  toFun g := ⟨fun w => atPrime w g,Eventually.of_forall fun w => atPrime_unit w g⟩
  map_one' := by
    apply RestrictedProduct.ext
    intro w
    exact map_one (atPrime w)
  map_mul' g h := by
    apply RestrictedProduct.ext
    intro w
    exact map_mul (atPrime w) g h

def cyclotomic (F : Type) [Field F] [NumberField F] [IsTotallyReal F] [Subsingleton (F →+* ℝ)] :
    Galois F →* 𝔸ᶠ[F]ˣ := (coordinates F).symm.toMonoidHom.comp (assembled F)

theorem continuous_character (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
    [Subsingleton (F →+* ℝ)] : Continuous (cyclotomic F) := by
  let f : Galois F → ∀ w : HeightOneSpectrum (𝓞 F), (localUnits w : Set (w.adicCompletion F)ˣ) :=
    fun g w => ⟨atPrime w g,atPrime_unit w g⟩
  have c : Continuous f := continuous_pi fun w => (atPrime_continuous w).subtype_mk _
  have ct : Continuous (assembled F) := RestrictedProduct.isEmbedding_structureMap.continuous.comp c
  exact (assemble_continuous F).comp ct

theorem evaluation (g : Galois F) : component v (cyclotomic F g) = atPrime v g := by
  rw [← coordinates_apply]
  change coordinates F ((coordinates F).symm (assembled F g)) v = _
  rw [MulEquiv.apply_symm_apply]
  rfl

theorem integral_character (g : Galois F) : cyclotomic F g ∈ (integral F).units := by
  have h (w : Pl) : component w (cyclotomic F g) ∈ localUnits w :=
    (evaluation w g).symm ▸ atPrime_unit w g
  exact ⟨fun w => (h w).1, fun w => (h w).2⟩

variable (P : FrobeniusPlaces F)

theorem inertia_support (g : Galois F) (hg : g ∈ P.inertiaGroup v) :
    Supported v (cyclotomic F g) := by
  intro w ne
  have diff : prime v ≠ prime w := fun e => ne (unique w v (by rw [← e]; exact mem v))
  rw [← component_val,evaluation,atPrime,MonoidHom.comp_apply,on_inertia v P diff g hg,
    map_one,Units.val_one]

theorem inertia_onto (u : (Kᵥ)ˣ) (hu : u ∈ localUnits v) :
    ∃ g ∈ P.inertiaGroup v, component v (cyclotomic F g) = u := by
  obtain ⟨a,rfl⟩ := unit_surj v u hu
  have small : ‖(prime v : Kᵥ)‖ < 1 := by
    have h := maps_small _ (backward v) (Padic.norm_p_lt_one (p := prime v))
    rwa [map_natCast] at h
  obtain ⟨g,hg,eq⟩ := LocalInertia.power_onto small (uniform v) a
  refine ⟨P.decomposition v g,⟨g,hg,rfl⟩,?_⟩
  rw [evaluation,atPrime,MonoidHom.comp_apply,on_decomposition,eq]

end RationalPlace
end
end ACSP.FiniteIdeles
