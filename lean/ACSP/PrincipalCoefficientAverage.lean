import ACSP.DivisionFactorTransfer
import ACSP.EvenDivisionUnits

/-! # Principal units annihilate the average of a large irreducible representation -/
namespace ACSP.OddDivision
open MeasureTheory NumberField IsDedekindDomain HeightOneSpectrum Hermitian Hermitian.QuaternionModel
open WithZero IsLocalRing
open scoped Pointwise NNReal ENNReal
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {A : Type} [NormedDivisionRing A] [StarRing A] [Algebra (v.adicCompletion F) A]
    (C : QuaternionModel (v.adicCompletion F) A)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "kᵥ" => ResidueField (v.adicCompletionIntegers F)
local notation "qv" => v.asIdeal.absNorm

open ClassSet Picard Weil Filter Topology
variable [IsUltrametricDist A] [ProperSpace A]
    (norm : ∀ x, ‖x‖ = C.absolute x)
    {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {τ : Aˣ →* E ≃ₗ[ℂ] E} (sm : Smooth τ)
    (irr : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤)
    (large : 2 < Module.finrank ℂ E)

include norm irr large in
theorem principal_no_fixed {x : E} (fixed : ∀ u ∈ principalSubgroup A, τ u x = x) :
    x = 0 := by
  by_contra nx
  have st : Stable τ ⊤ := fun _ _ _ => Submodule.mem_top
  have simple : ∀ W ≤ ⊤, Stable τ W → W ≠ ⊥ → W = ⊤ := fun W _ => irr W
  have all := fixed_norm_kernel (H := principalSubgroup A) (ν := C.normUnits) st simple
    (fun g _ hu => principal_conjugate g hu) (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ E))
    nx (fun d hd _ => fixed d hd)
  have le := principal_bound C norm C.normUnits st simple all
  rw [finrank_top] at le
  exact large.not_ge le

include sm in
omit [StarRing A] in
theorem finite_principal_image : Finite ((principalSubgroup A).map τ) := by
  let U := principalSubgroup A
  let _ : CompactSpace U := isCompact_iff_compactSpace.mp (compact_principal_units A)
  have lc : IsLocallyConstant (fun u : U => τ u.val) := by
    apply IsLocallyConstant.iff_eventually_eq _ |>.mpr
    intro u
    let b := Module.finBasis ℂ E
    have h : ∀ᶠ a : U in 𝓝 u, ∀ i, τ a.val (b i) = τ u.val (b i) :=
      eventually_all.mpr fun i => ((sm (b i)).comp_continuous continuous_subtype_val).eventually_eq u
    filter_upwards [h] with a ha
    exact LinearEquiv.toLinearMap_injective (b.ext ha)
  have eq : ((U.map τ) : Set (E ≃ₗ[ℂ] E)) = Set.range (fun u : U => τ u.val) := by
    ext a
    exact ⟨fun ⟨g,h,e⟩ => ⟨⟨g,h⟩,e⟩,fun ⟨g,e⟩ => ⟨_,g.property,e⟩⟩
  exact (show Set.Finite ((U.map τ) : Set (E ≃ₗ[ℂ] E)) by rw [eq]; exact lc.range_finite).to_subtype

include norm irr large in
theorem principal_sum_zero [Fintype ((principalSubgroup A).map τ)]
    (x : E) : (∑ a : (principalSubgroup A).map τ, a.val x) = 0 := by
  apply principal_no_fixed C norm irr large
  intro u hu
  let a : (principalSubgroup A).map τ := ⟨τ u,u,hu,rfl⟩
  rw [map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ (fun _ => rfl)

/-- Inverse arguments give the matrix coefficients of the dual. -/
def zetaCoefficient (τ : Aˣ →* E ≃ₗ[ℂ] E) (x : E) (p : E →ₗ[ℂ] ℂ) (dual : Bool)
    (u : Aˣ) : ℂ := p (τ (if dual then u⁻¹ else u) x)

include norm irr large in
theorem coefficient_sum_zero [Fintype ((principalSubgroup A).map τ)] (x : E)
    (p : E →ₗ[ℂ] ℂ) (dual : Bool)
    (lift : ((principalSubgroup A).map τ) → Aˣ) (hl : ∀ a, τ (lift a) = a.val)
    (g : Aˣ) : (∑ a, zetaCoefficient τ x p dual (lift a * g)) = 0 := by
  cases dual
  · simp only [zetaCoefficient,Bool.false_eq_true,↓reduceIte,map_mul,hl,LinearEquiv.mul_apply]
    rw [← map_sum,principal_sum_zero C norm irr large,map_zero]
  simp only [zetaCoefficient,↓reduceIte,mul_inv_rev,map_mul,map_inv τ (lift _),hl,
    LinearEquiv.mul_apply]
  have eq : (∑ a : (principalSubgroup A).map τ, a.val⁻¹ x) = 0 :=
    (Fintype.sum_equiv (Equiv.inv ((principalSubgroup A).map τ)) (fun a => a.val⁻¹ x) (fun a => a.val x) (fun _ => rfl)).trans
      (principal_sum_zero C norm irr large x)
  rw [← map_sum,← map_sum,eq,map_zero,map_zero]

end
end ACSP.OddDivision
