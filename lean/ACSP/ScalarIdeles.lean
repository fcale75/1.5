import ACSP.RationalNorm
import ACSP.LevelRefinement

/-! # Integral scalar ideles and the square in the reduced norm -/
namespace ACSP
open NumberField IsDedekindDomain HeightOneSpectrum ClassSet FiniteIdeles
open scoped NumberField.AdeleRing
noncomputable section

variable {F D A : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : Hermitian.QuaternionModel F D)

def scalarUnits (F D : Type) [Field F] [DivisionRing D] [Algebra F D] : Fˣ →* Dˣ :=
  Units.map (algebraMap F D).toMonoidHom

theorem Hermitian.QuaternionModel.norm_scalarUnit (x : Fˣ) :
    B.normUnits (scalarUnits F D x) = x^2 := by
  apply Units.ext
  change B.nrd (algebraMap F D x.val) = (x^2).val
  apply (algebraMap F D).injective
  rw [B.nrd_scalar,B.star_scalar,Units.val_pow_eq_pow_val,map_pow,pow_two]

variable [NumberField F]

theorem FiniteIdeles.unit_mem (x : (𝓞 F)ˣ) :
    (data F).δ (globalUnit F x) ∈ (integral F).units := by
  have mem (a : (𝓞 F)ˣ) : ((data F).δ (globalUnit F a)).val ∈ integral F := by
    intro v
    exact coe_algebraMap_mem (𝓞 F) F v a.val
  rw [Submonoid.mem_units_iff,← map_inv,← map_inv]
  exact ⟨mem x,mem x⁻¹⟩

namespace ClassSet
variable [Group A] [TopologicalSpace A] {rat : Dˣ →* A}

structure ScalarIdeles (rat : Dˣ →* A) (F : Type) [Field F] [NumberField F] [Algebra F D] where
  s : 𝔸ᶠ[F]ˣ →* A
  cont : Continuous s
  central : s.range ≤ Subgroup.center A
  rational : ∀ x, s ((data F).δ x) = rat (scalarUnits F D x)

namespace ScalarIdeles
variable (S : ScalarIdeles rat F)

def K := (integral F).units.map S.s

omit [StarRing D] in
theorem compact : CompactSpace S.K :=
  isCompact_iff_compactSpace.mp ((integral_units F).image S.cont)

omit [StarRing D] in
theorem center : S.K ≤ Subgroup.center A := by
  rintro _ ⟨x,_,rfl⟩
  exact S.central ⟨x,rfl⟩

omit [StarRing D] in
theorem member (a : (𝓞 F)ˣ) : rat (scalarUnits F D (globalUnit F a)) ∈ S.K :=
  ⟨_,unit_mem a,S.rational _⟩

theorem square {ν : A →* 𝔸ᶠ[F]ˣ} (h : ∀ x, ν (rat x) = (data F).δ (B.normUnits x)) (a : (𝓞 F)ˣ) :
    ∃ z ∈ S.K, z ∈ rat.range ∧ ν z = ((data F).δ (globalUnit F a))^2 := by
  refine ⟨_,S.member a,⟨_,rfl⟩,?_⟩
  rw [h,B.norm_scalarUnit,map_pow]

end ScalarIdeles
end ClassSet
end
end ACSP
