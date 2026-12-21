import ACSP.LocalInertiaNorm

/-! # The cyclic norm group at a finite place -/
namespace ACSP.LocalIndex
open NumberField IsDedekindDomain Hermitian Arithmetic.FiniteIsometries FiniteIdeles
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
variable {E : Type} [Field E] [NumberField E] (v : HeightOneSpectrum (𝓞 E))
local notation "K" => v.adicCompletion E

theorem small_prime : ‖(below v : K)‖ < 1 := by
  have h := (FinitePlace.norm_lt_one_iff_mem E v _).mpr (below_mem v)
  change ‖algebraMap E K (algebraMap (𝓞 E) E (below v : 𝓞 E))‖ < 1 at h
  rwa [map_natCast,map_natCast] at h

theorem valuation_onto : Function.Surjective (parityVal v) := by
  obtain ⟨u,hu⟩ := parityVal_one v
  intro z
  refine ⟨u ^ z.toAdd,?_⟩
  apply Multiplicative.toAdd.injective
  rw [map_zpow,toAdd_zpow,hu,smul_eq_mul,mul_one]

variable (M : IntermediateField (v.adicCompletion E) (AlgebraicClosure (v.adicCompletion E)))
    [FiniteDimensional (v.adicCompletion E) M] [IsGalois (v.adicCompletion E) M]
    [IsCyclic Gal(M/v.adicCompletion E)]
local notation "N" => Units.map (Algebra.norm K (S := M))

theorem completion_index : (N).range.index = Module.finrank K M := by
  have : Fact (below v).Prime := ⟨below_prime v⟩
  exact cyclic_index K M (small_prime v)

theorem completion_units (fix : ∀ x : M, ∀ g ∈ LocalInertia.inertia K, g x.val = x.val) :
    localUnits v ≤ (N).range := by
  have : Fact (below v).Prime := ⟨below_prime v⟩
  apply le_trans _ (unramified_norm M (small_prime v) fix (parityVal v)
    (valuation_onto v) AtOdd.parityVal_eq)
  intro a ha
  apply MonoidHom.mem_ker.mpr
  refine (AtOdd.parityVal_eq (y := 1) ?_).trans (map_one _)
  have ht : ‖a.val‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.mpr ha.1
  have hi : ‖(a⁻¹).val‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.mpr ha.2
  rw [Units.val_inv_eq_inv_val,norm_inv] at hi
  rw [Units.val_one,norm_one]
  exact le_antisymm ht ((inv_le_one₀ (norm_pos_iff.mpr a.ne_zero)).mp hi)

end
end ACSP.LocalIndex
