import ACSP.IdeleTopology
import ACSP.NormPlaces

/-! # Rational elements whose finite ideles belong to compact subgroups -/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain HeightOneSpectrum Filter Topology FractionalIdeal
open scoped NumberField.AdeleRing
noncomputable section
variable {F A : Type} [Field F] [NumberField F] [Group A] [TopologicalSpace A]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]

theorem locally_constant (v : Pl) : IsLocallyConstant (val v) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have near : ∀ᶠ y in 𝓝 x, x⁻¹ * y ∈ (integral F).units :=
    (continuous_const.mul continuous_id).continuousAt.eventually
      ((open_units F).eventually_mem (by simp))
  filter_upwards [near] with y hy
  have h := (units_iff _).mp hy v
  rw [map_mul,map_inv,inv_mul_eq_one] at h
  exact h.symm

def globalUnit (F : Type) [Field F] [NumberField F] : (𝓞 F)ˣ →* Fˣ :=
  Units.map (algebraMap (𝓞 F) F).toMonoidHom

theorem rational_unit {a : Fˣ} (units : ∀ v, val v ((data F).δ a) = 1) :
    ∃ u, globalUnit F u = a := by
  apply SquareClasses.principal_one (R := 𝓞 F)
  apply Units.ext
  rw [Units.val_one,← finprod_heightOneSpectrum_factorization' F
    (toPrincipalIdeal (𝓞 F) F a).ne_zero]
  have h (v : Pl) : v.valuationOfNeZero a = 1 := (agrees v a).symm.trans (units v)
  simp only [SquareClasses.principal_count,h]
  simp

theorem unit_of_compact {ν : A →* Adˣ} (ct : Continuous ν)
    {U : Subgroup A} (cp : IsCompact (U : Set A)) {a : Fˣ}
    (ha : (data F).δ a ∈ U.map ν) : ∃ u, globalUnit F u = a := by
  obtain ⟨x,hx,eq⟩ := ha
  apply rational_unit
  intro v
  rw [← eq]
  exact ClassSet.valuation_trivial cp ((val v).comp ν) ((locally_constant v).comp_continuous ct) x hx

end
end ACSP.FiniteIdeles
