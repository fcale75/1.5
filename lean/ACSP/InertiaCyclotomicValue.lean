import ACSP.InertiaCyclotomic

/-! # Unramifiedness and Frobenius values of the 2-adic cyclotomic character -/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain HeightOneSpectrum IsUltrametricDist
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "K₂" => PadicAlgCl 2
open Arithmetic.FiniteIsometries.AtOdd
open scoped NumberField.AdeleRing
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  LocalInertia.closureNorm LocalInertia.ultra
variable (C : Reciprocity F) {v : HeightOneSpectrum (𝓞 F)}
local notation "Kᵥ" => v.adicCompletion F
local notation "Ω" => AlgebraicClosure (v.adicCompletion F)


theorem two_unit (hv : AwayFromTwo v) : ‖(2:Ω)‖ = 1 := by
  rw [← map_ofNat (algebraMap Kᵥ Ω),LocalInertia.norm_base,
    ← map_ofNat (algebraMap F Kᵥ),Valued.toNormedField.norm_eq_one_iff]
  have eq := coe_val v ((data F).δ (Units.mk0 (2:F) two_ne_zero))
  rw [show val v _ = 1 from hv,WithZero.coe_one] at eq
  exact eq.symm

theorem cyclo_unramified (hi : usualInertia C) (hv : AwayFromTwo v) :
    C.inertia v ≤ (cyclo₂ F).ker := by
  rw [hi v]
  rintro _ ⟨g,hg,rfl⟩
  apply MonoidHom.mem_ker.mpr
  apply Units.ext
  rw [Units.val_one,← Nat.cast_one (R := K₂)]
  apply cyclo_value
  intro n x hx
  rw [pow_one]
  apply (C.embed v).injective
  rw [C.decomposition_action]
  have ht : (C.embed v x) ^ 2 ^ n = 1 := by rw [← map_pow,hx,map_one]
  exact root_separation (two_unit hv) (by rw [← map_pow,ht,map_one]) ht
    (hg _ (root_norm ht).le)

theorem cyclo_frob (hf : usualFrobenius C) (hv : AwayFromTwo v) :
    (cyclo₂ F (C.frob v)).val = v.asIdeal.absNorm := by
  apply cyclo_value
  intro n x hx
  apply (C.embed v).injective
  rw [C.action,map_pow]
  have ht : (C.embed v x) ^ 2 ^ n = 1 := by rw [← map_pow,hx,map_one]
  exact root_separation (n := n) (two_unit hv) (by rw [← map_pow,ht,map_one])
    (by rw [← pow_mul,mul_comm,pow_mul,ht,one_pow]) (hf v _ (root_norm ht).le)

def ArtinAtUnits : Prop :=
  ∀ χ : 𝔸ᶠ[F]ˣ →* K₂ˣ, (Set.range χ).Finite → IsLocallyConstant χ →
    (∀ a : Fˣ, (∀ σ : F →+* ℝ, 0 < σ a.val) → χ ((data F).δ a) = 1) →
      ∃ η : Galois F →* K₂ˣ, IsLocallyConstant η ∧
        ∀ w : Pl, (∀ z, Supported w z → z ∈ (integral F).units → χ z = 1) →
          C.inertia w ≤ η.ker ∧ ∀ z, Uniformizer w z → η (C.frob w) = χ z

def abelian (hi : usualInertia C) (hf : usualFrobenius C) (h : ArtinAtUnits C) :
    AbelianInput C where
  artin := h
  cyclotomic := cyclo₂ F
  continuous := cyclo_continuous
  good _ hv := ⟨cyclo_unramified C hi hv,cyclo_frob C hf hv⟩

end
end ACSP.FiniteIdeles
