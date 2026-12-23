import ACSP.HurwitzCompletedOrder
import ACSP.IntegralRowBasis

/-! # Intersecting the completed Hurwitz orders with the rational algebra -/
namespace ACSP.Hurwitz.Arithmetic.LocalOrder
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain HeightOneSpectrum
open ACSP.Arithmetic Topology Filter
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable (v : HeightOneSpectrum (𝓞 ℚ))
local notation "Kᵥ" => v.adicCompletion ℚ
local notation "Oᵥ" => v.adicCompletionIntegers ℚ
local notation "Dᵥ" => hamilton.completed v
local notation "ι" => scalarMap v

theorem integer_iff (x : ℚ) : (∃ n : ℤ, (n : ℚ) = x) ↔
    ∀ w : HeightOneSpectrum (𝓞 ℚ), scalarMap w x ∈ w.adicCompletionIntegers ℚ := by
  constructor
  · rintro ⟨n,rfl⟩ w
    rw [map_intCast]
    exact intCast_mem _ _
  intro h
  have e : x ∈ (algebraMap (𝓞 ℚ) ℚ).range := by
    apply mem_integers_of_valuation_le_one
    intro w
    rw [← adicCompletion.valued_coe ℚ w]
    exact h w
  obtain ⟨n,rfl⟩ := e
  exact ⟨Rat.ringOfIntegersEquiv n,Rat.ringOfIntegersEquiv_apply_coe n⟩

theorem local_entries (x : Q) : hamilton.toLocal (ι) x ∈ completedOrder v ↔
    ι (x.re-x.imK) ∈ Oᵥ ∧ ι (x.imI-x.imK) ∈ Oᵥ ∧
    ι (x.imJ-x.imK) ∈ Oᵥ ∧ ι (2*x.imK) ∈ Oᵥ := by
  rw [map_sub,map_sub,map_sub,map_mul,map_ofNat]
  rfl

theorem order_iff (x : Q) : x ∈ order ↔
    ∀ w : HeightOneSpectrum (𝓞 ℚ), hamilton.toLocal (scalarMap w) x ∈ completedOrder w := by
  simp only [local_entries,forall_and,← integer_iff]
  constructor
  · rintro ⟨a,b,c,d,rfl⟩
    refine ⟨⟨a,?_⟩,⟨b,?_⟩,⟨c,?_⟩,⟨d,?_⟩⟩ <;> simp [coord]; ring
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩⟩
  refine ⟨a,b,c,d,?_⟩
  apply Quaternion.ext <;> simp only [coord,ha,hb,hc,hd] <;> ring

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
