import ACSP.IntegralSplitMatrix

/-! # The completed global order is the full product of local integer rings -/
namespace ACSP.Auxiliary.SplitAt
open NumberField IsDedekindDomain Matrix EmbeddingPrime
open scoped TensorProduct Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]
local notation "T" => E →ₐ[ℚ] ℚ_[p]
local notation "O" => ℤ_[p]
local notation "A" => ℤ_[p] ⊗[ℤ] (𝓞 E)

def integerEvaluation (E : Type) [Field E] [NumberField E] (p : ℕ) [Fact p.Prime] :
    ℤ_[p] ⊗[ℤ] (𝓞 E) →ₐ[ℤ_[p]] ((E →ₐ[ℚ] ℚ_[p]) → ℤ_[p]) :=
  AlgHom.pi (fun i => AlgHom.liftEquiv ℤ ℤ_[p] (𝓞 E) ℤ_[p] (integers i.toRingHom).toIntAlgHom)

theorem integerEvaluation_tmul (c : O) (a : 𝓞 E) (i : T) :
    integerEvaluation E p (c ⊗ₜ[ℤ] a) i = c * integers i.toRingHom a := rfl

theorem integerEvaluation_surjective (s : SplitAt E p) :
    Function.Surjective (integerEvaluation E p) := by
  intro x
  obtain ⟨a,c,h⟩ := integral_interpolation s x
  refine ⟨∑ j, c j ⊗ₜ[ℤ] a j,funext fun i => ?_⟩
  rw [map_sum,Finset.sum_apply]
  exact h i

theorem integerEvaluation_bijective (s : SplitAt E p) :
    Function.Bijective (integerEvaluation E p) := by
  have rank : Module.finrank (O) (A) = Module.finrank (O) ((T) → O) := by
    rw [Module.finrank_baseChange,RingOfIntegers.rank,Module.finrank_pi,s.count]
  let e := LinearEquiv.ofFinrankEq _ _ rank
  have sur := integerEvaluation_surjective s
  have inj := IsNoetherian.injective_of_surjective_endomorphism
    (e.symm.toLinearMap.comp (integerEvaluation E p).toLinearMap) (e.symm.surjective.comp sur)
  exact ⟨fun _ _ h => inj (congrArg e.symm h),sur⟩

def integerProduct (s : SplitAt E p) : (A) ≃ₐ[O] ((T) → O) :=
  AlgEquiv.ofBijective _ (integerEvaluation_bijective s)

theorem integerProduct_tmul (s : SplitAt E p) (c : O) (a : 𝓞 E) (i : T) :
    (integerProduct s (c ⊗ₜ[ℤ] a) i : ℚ_[p]) =
      s.product ((c : ℚ_[p]) ⊗ₜ[ℚ] (algebraMap (𝓞 E) E a)) i := rfl

end
end ACSP.Auxiliary.SplitAt
