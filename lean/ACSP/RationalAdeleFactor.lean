import ACSP.PELProductSpectral
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-! # Projection to a rational prime and extension by zero -/
namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix NumberField IsDedekindDomain Geometric Local Topology
open scoped Matrix NumberField.AdeleRing TensorProduct Classical
noncomputable section
local notation "S" => 𝔸ᶠ[ℚ]
local notation "P" => HeightOneSpectrum (𝓞 ℚ)
variable (t : ℕ) [Fact t.Prime]
local notation "k" => ℚ_[t]

open Rat.HeightOneSpectrum

def auxPlace : P := primesEquiv.symm (⟨t,Fact.out⟩ : Nat.Primes)

theorem auxPlace_iff (u : P) : (t : 𝓞 ℚ) ∈ u.asIdeal ↔ u = auxPlace t := by
  have h : natGenerator u ∣ t ↔ (t : 𝓞 ℚ) ∈ u.asIdeal := by
    rw [natGenerator_dvd_iff,← map_natCast (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)),
      Ideal.apply_mem_of_equiv_iff]
  have eq : primesEquiv (auxPlace t) = (⟨t,Fact.out⟩ : Nat.Primes) :=
    primesEquiv.apply_symm_apply _
  rw [← h,← primesEquiv.apply_eq_iff_eq,eq]
  refine Iff.trans ?_ (Subtype.ext_iff (a1 := primesEquiv u) (a2 := (⟨t,Fact.out⟩ : Nat.Primes))).symm
  change natGenerator u ∣ t ↔ natGenerator u = t
  exact (Nat.prime_dvd_prime_iff_eq (prime_natGenerator u) Fact.out)

def auxEquiv : k ≃A[ℚ] (auxPlace t).adicCompletion ℚ :=
  Padic.adicCompletionEquiv (𝓞 ℚ) (⟨t,Fact.out⟩ : Nat.Primes)

def auxProjection : (S) →ₐ[ℚ] k :=
  (auxEquiv t).symm.toAlgEquiv.toAlgHom.comp (evalAt (auxPlace t)).toRatAlgHom

theorem auxProjection_continuous : Continuous (auxProjection t) :=
  (auxEquiv t).symm.continuous.comp (continuous_evalAt _)

local notation "O" => fun u : P => HeightOneSpectrum.adicCompletionIntegers ℚ u

def auxInclude : k →ₗ[ℚ] (S) where
  toFun x := RestrictedProduct.single (O) (auxPlace t) (auxEquiv t x)
  map_add' x y := by rw [map_add,RestrictedProduct.single_add]; rfl
  map_smul' r x := by
    apply FiniteAdeleRing.ext
    intro u
    change RestrictedProduct.single (O) (auxPlace t) (auxEquiv t (r • x)) u =
      algebraMap ℚ (u.adicCompletion ℚ) r * RestrictedProduct.single (O) (auxPlace t) (auxEquiv t x) u
    by_cases e : u = auxPlace t
    · subst u
      rw [RestrictedProduct.single_eq_same,RestrictedProduct.single_eq_same,map_smul,Algebra.smul_def]
    rw [RestrictedProduct.single_eq_of_ne _ _ e,RestrictedProduct.single_eq_of_ne _ _ e,mul_zero]

theorem auxProjection_include (x : k) : auxProjection t (auxInclude t x) = x := by
  change (auxEquiv t).symm (RestrictedProduct.single (O) (auxPlace t) (auxEquiv t x) (auxPlace t)) = x
  rw [RestrictedProduct.single_eq_same,ContinuousAlgEquiv.symm_apply_apply]

theorem auxInclude_other (x : k) (u : P) (hu : (t : 𝓞 ℚ) ∉ u.asIdeal) :
    auxInclude t x u = 0 :=
  RestrictedProduct.single_eq_of_ne (O) _ (mt (auxPlace_iff t u).mpr hu)

theorem auxInclude_projection (x : S) :
    auxInclude t (auxProjection t x) = (1 - outside ℚ t) * x := by
  apply FiniteAdeleRing.ext
  intro u
  change auxInclude t _ u = (1 - outside ℚ t u) * x u
  by_cases hu : (t : 𝓞 ℚ) ∈ u.asIdeal
  · rw [at_prime u hu,sub_zero,one_mul]
    rw [(auxPlace_iff t u).mp hu]
    change RestrictedProduct.single (O) (auxPlace t)
      (auxEquiv t ((auxEquiv t).symm (x (auxPlace t)))) (auxPlace t) = _
    rw [RestrictedProduct.single_eq_same,ContinuousAlgEquiv.apply_symm_apply]
  rw [auxInclude_other t _ u hu,at_other u hu,sub_self,zero_mul]

open Filter RestrictedProduct
theorem auxInclude_continuous : Continuous (auxInclude t) := by
  let V := ({auxPlace t} : Set (P))ᶜ
  have big : cofinite ≤ 𝓟 V := le_principal_iff.mpr (Set.finite_singleton _).compl_mem_cofinite
  let f : k → RestrictedProduct (fun u : P => u.adicCompletion ℚ)
      (fun u => (u.adicCompletionIntegers ℚ : Set (u.adicCompletion ℚ))) (𝓟 V) :=
    fun x => RestrictedProduct.mk (fun u => auxInclude t x u)
      (eventually_principal.mpr fun u hu => by
        rw [auxInclude_other t x u (mt (auxPlace_iff t u).mp hu)]
        exact (u.adicCompletionIntegers ℚ).zero_mem)
  have ct : Continuous f := by
    apply continuous_rng_of_principal_iff_forall.mpr
    intro u
    change Continuous (fun x => auxInclude t x u)
    by_cases hu : (t : 𝓞 ℚ) ∈ u.asIdeal
    · rw [(auxPlace_iff t u).mp hu]
      change Continuous (fun x => RestrictedProduct.single (O) (auxPlace t)
        (auxEquiv t x) (auxPlace t))
      simp only [RestrictedProduct.single_eq_same]
      exact (auxEquiv t).continuous
    simp only [fun x => auxInclude_other t x u hu]
    exact continuous_const
  exact (continuous_inclusion big).comp ct

end
end ACSP.Picard.Sim.Away.Quadratic

