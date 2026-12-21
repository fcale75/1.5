import ACSP.TraceLattice
import ACSP.HamiltonPrime
import ACSP.CompletionComparison
import Mathlib.RingTheory.Trace.Basic

/-!
# The completion at an odd place as a finite extension of ℚₚ

The absolute values on ℚ are equivalent. Extend the rational embedding
by continuity and use density of F to see that ℚₚ ⊗ F maps onto Fᵥ.
-/
namespace ACSP.Arithmetic.HamiltonSplit.OddPlace
open Hermitian NumberField IsDedekindDomain Module Sp Sp.Parameter
open scoped TensorProduct
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
noncomputable section
variable {F : Type} [Field F] [NumberField F] (v : OddPlace F)
local notation "K" => FieldAt v
local notation "κ" => (𝓞 F) ⧸ v.val.asIdeal

theorem prime_fact (v : OddPlace F) : Fact v.p.Prime := ⟨v.prime⟩
attribute [local instance] prime_fact

theorem rational_small (x : ℚ) (h : ‖(x : K)‖ < 1) : ‖(x : ℚ_[v.p])‖ < 1 := by
  have den : ‖(x.den : K)‖ ≤ 1 := by
    have e := FinitePlace.norm_le_one F v.val (x.den : 𝓞 F)
    change ‖algebraMap F K (algebraMap (𝓞 F) F (x.den : 𝓞 F))‖ ≤ 1 at e
    rwa [map_natCast, map_natCast] at e
  have num : ‖(x.num : K)‖ < 1 := by
    have e : (x.den : K) * x = (x.num : K) := by
      exact_mod_cast Rat.den_mul_eq_num x
    rw [← e, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) den).trans_lt h
  have dv : (v.p : ℤ) ∣ x.num := by
    rw [← CharP.intCast_eq_zero_iff κ v.p, ← map_intCast (Ideal.Quotient.mk v.val.asIdeal),
      Ideal.Quotient.eq_zero_iff_mem, ← FinitePlace.norm_lt_one_iff_mem F]
    change ‖algebraMap F K (algebraMap (𝓞 F) F (x.num : 𝓞 F))‖ < 1
    rwa [map_intCast, map_intCast]
  have eq : ‖(x.den : ℚ_[v.p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr (x.reduced.of_dvd_left (Int.natCast_dvd.mp dv))
  have e : (x.den : ℚ_[v.p]) * x = (x.num : ℚ_[v.p]) := by
    exact_mod_cast Rat.den_mul_eq_num x
  have sm := (Padic.norm_intCast_lt_one_iff (p := v.p)).mpr dv
  rwa [← e, norm_mul, eq, one_mul] at sm

theorem rational_embedding : ∃ f : ℚ_[v.p] →+* K, Continuous f := by
  let i := algebraMap ℚ ℚ_[v.p]
  let j := algebraMap ℚ K
  have small : ‖j (v.p : ℚ)‖ < 1 := by rw [map_natCast]; exact v.decay
  have ne : (v.p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr v.prime.ne_zero
  have rel : ((NormedField.toAbsoluteValue K).comp j.injective).IsEquiv
      ((NormedField.toAbsoluteValue ℚ_[v.p]).comp i.injective) :=
    AbsoluteValue.isEquiv_of_lt_one_imp ⟨v.p,ne,small.ne⟩ (v.rational_small)
  obtain ⟨f,c,_⟩ := PrimeTopology.extension i j (Padic.denseRange_ratCast v.p)
    (fun x y => (rel.lt_iff_lt (x := x) (y := y)).mpr) _ ne small
  exact ⟨f,c⟩

@[instance_reducible] def padicAlgebra : Algebra ℚ_[v.p] K :=
  (v.rational_embedding.choose).toAlgebra
attribute [local instance] padicAlgebra

theorem scalar_continuous : ContinuousSMul ℚ_[v.p] K :=
  continuousSMul_of_algebraMap _ _ v.rational_embedding.choose_spec
attribute [local instance] scalar_continuous

theorem finite : FiniteDimensional ℚ_[v.p] K := by
  let Φ : ℚ_[v.p] ⊗[ℚ] F →ₗ[ℚ_[v.p]] K := (Algebra.TensorProduct.lift
    (Algebra.algHom ℚ_[v.p] ℚ_[v.p] K) (Algebra.algHom ℚ F K)
    (fun _ _ => mul_comm ..)).toLinearMap
  have dense : DenseRange Φ := by
    apply (v.val.denseRange_algebraMap F).mono
    rintro _ ⟨a,rfl⟩
    exact ⟨1 ⊗ₜ[ℚ] a,by simp [Φ, Algebra.algHom]⟩
  apply Module.Finite.of_surjective Φ
  rw [← Set.range_eq_univ, ← Φ.coe_range, ← Φ.range.closed_of_finiteDimensional.closure_eq]
  exact dense.closure_range

end
end ACSP.Arithmetic.HamiltonSplit.OddPlace
