import ACSP.TraceIntegralParts

/-! # Testing integrality of a combination at all places over p -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Module Topology NumberField IsDedekindDomain Filter Inversion Sp Sp.Parameter
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical
variable {F J : Type} [Field F] [NumberField F] [Fintype J] [DecidableEq J]
    (v w : OddPlace F)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => FieldAt v
local notation "Kᵥ'" => FieldAt w
local notation "σᵥ" => algebraMap F (FieldAt v)
local notation "σᵥ'" => algebraMap F (FieldAt w)
namespace OddPlace

variable {p : ℕ} [hp : Fact p.Prime]


def IntegralCombination (b : Basis J ℚ F) (x : J → ℚ_[p]) : Prop :=
  ∀ t : OddPlace F, p = t.p → ∃ f : ℚ_[p] →+* FieldAt t,
    (∀ z ∈ PadicInt.subring p, f z ∈ ringAt t) ∧
    ∑ j, algebraMap F (FieldAt t) (b j) * f (x j) ∈ ringAt t

theorem base_mem (t : OddPlace F) [Algebra ℚ_[p] (FieldAt t)] [ContinuousSMul ℚ_[p] (FieldAt t)] :
    ∀ z ∈ PadicInt.subring p, algebraMap ℚ_[p] (FieldAt t) z ∈ ringAt t :=
  fun z h => integral_base (ringAt t)
    (isCompact_iff_compactSpace.mpr (FiniteIdeles.local_compact t.val)) (⟨z,h⟩ : ℤ_[p])

theorem integral_combination (b : Basis J ℚ F) (x : Kᵥ) (hx : x ∈ ringAt v) :
    IntegralCombination b (v.traceCoordinates b x) := by
  intro t ht
  by_cases eq : v = t
  · subst t
    refine ⟨algebraMap ℚ_[v.p] Kᵥ,base_mem v,?_⟩
    rwa [local_sum]
  obtain ⟨A,cont,fin⟩ := base_algebra t ht
  refine ⟨algebraMap ℚ_[v.p] (FieldAt t),base_mem t,?_⟩
  have zero := TraceProjection.other (K := ℚ_[v.p]) b (σᵥ) (algebraMap F (FieldAt t))
    (dense_pair v t eq) x
  exact zero.symm ▸ (ringAt t).zero_mem

omit [DecidableEq J] in
theorem integral_quotient {b : Basis J ℚ F} (odd : Odd p) (u : J → 𝓞 F)
    (hu : ∀ i, b i = algebraMap (𝓞 F) F (u i))
    (x : J → ℚ_[p]) (h : IntegralCombination b x)
    (n : ℕ) (a : J → ℕ) (ha : ∀ i, x i - (a i : ℚ_[p]) / p^n ∈ PadicInt.subring p) :
    algebraMap (𝓞 F) F (∑ j, u j * (a j : 𝓞 F)) / (p : F)^n ∈
      (algebraMap (𝓞 F) F).range := by
  apply global_integer odd
  intro t ht
  obtain ⟨f,hf,mem⟩ := h t ht
  have sub : ∑ j, algebraMap F (FieldAt t) (b j) * f (x j - (a j : ℚ_[p]) / p^n) ∈ ringAt t := by
    refine (ringAt t).sum_mem fun j _ => (ringAt t).mul_mem ?_ (hf _ (ha j))
    rw [hu]
    exact HeightOneSpectrum.coe_algebraMap_mem (𝓞 F) F t.val (u j)
  have z := (ringAt t).sub_mem mem sub
  rw [← Finset.sum_sub_distrib] at z
  simp only [map_sub,mul_sub,sub_sub_cancel,map_div₀,map_pow,map_natCast,hu,
    ← mul_div_assoc] at z
  simp only [map_div₀,map_sum,map_mul,map_natCast,map_pow,Finset.sum_div]
  exact z

end OddPlace

end
end ACSP.Arithmetic.HamiltonSplit

