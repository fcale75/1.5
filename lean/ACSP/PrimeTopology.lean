import ACSP.EmbeddingPrime
import Mathlib.Analysis.AbsoluteValue.Equivalence

/-! # The absolute values of the finite completions -/
namespace ACSP.Hermitian
open NumberField IsDedekindDomain
noncomputable section

namespace PrimeTopology
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem nontrivial : (FinitePlace.mk v).val.IsNontrivial := by
  obtain ⟨a,ha,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  refine ⟨algebraMap (𝓞 F) F a,?_,((FinitePlace.norm_lt_one_iff_mem F v a).mpr ha).ne⟩
  exact (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr ne

theorem distinct {w : HeightOneSpectrum (𝓞 F)}
    (e : (FinitePlace.mk v).val.IsEquiv (FinitePlace.mk w).val) : v = w := by
  apply HeightOneSpectrum.ext
  ext a
  rw [← FinitePlace.norm_lt_one_iff_mem F,← FinitePlace.norm_lt_one_iff_mem F]
  exact e.lt_one_iff (x := algebraMap (𝓞 F) F a)

theorem norm (a : F) : ‖algebraMap F (v.adicCompletion F) a‖ = (FinitePlace.mk v).val a :=
  rfl

@[instance_reducible] def field : NontriviallyNormedField (v.adicCompletion F) :=
  NontriviallyNormedField.ofNormNeOne (by
    obtain ⟨a,ne,h⟩ := nontrivial v
    exact ⟨algebraMap F (v.adicCompletion F) a,
      (map_ne_zero_iff _ (algebraMap F (v.adicCompletion F)).injective).mpr ne,h⟩)

theorem charZero : CharZero (v.adicCompletion F) := by
  constructor
  intro m n h
  have e : (m : F) = (n : F) := (algebraMap F (v.adicCompletion F)).injective (by
    simpa only [map_natCast] using h)
  exact Nat.cast_injective e

end PrimeTopology
end
end ACSP.Hermitian
