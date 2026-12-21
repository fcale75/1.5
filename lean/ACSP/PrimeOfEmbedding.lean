import ACSP.LocalNormField
import ACSP.InertiaReduction
import ACSP.ClosedResidue
import ACSP.SUnitOrbits

/-! # The prime determined by a local embedding -/
namespace ACSP.LocalIndex
open NumberField IsDedekindDomain HeightOneSpectrum Hermitian Arithmetic.FiniteIsometries
open LocalInertia OddDivision TwoLines.PrimeGenerator
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  LocalInertia.closureNorm LocalInertia.ultra
variable {L T : Type} [Field L] [NormedField T] [IsUltrametricDist T]
local notation "ι" => algebraMap (𝓞 L) L

theorem integral_bound (j : L →+* T) (a : 𝓞 L) : ‖j ((ι) a)‖ ≤ 1 := by
  let O := Hecke.integers T
  let _ : IsIntegrallyClosed O := (ValuationRing.integers O T).isIntegrallyClosed
  have h : IsIntegral O (j ((ι) a)) :=
    IsIntegral.map_of_comp_eq (algebraMap ℤ O) j (Subsingleton.elim _ _) (RingOfIntegers.isIntegral_coe a)
  obtain ⟨x,hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  rw [← hx]
  exact x.property

variable {E : Type} [Field E] [NumberField E] [NumberField L] (v : HeightOneSpectrum (𝓞 E))
local notation "K" => v.adicCompletion E
local notation "Ω" => AlgebraicClosure (v.adicCompletion E)
variable (j : L →+* AlgebraicClosure (v.adicCompletion E))

def primeOf : HeightOneSpectrum (𝓞 L) where
  asIdeal := (smallIdeal Ω).comap ((j.comp (ι)).codRestrict (order Ω) (integral_bound j))
  isPrime := by
    have : (smallIdeal Ω).IsMaximal := AtOdd.maximal_small _
    exact Ideal.comap_isPrime _ _
  ne_bot := by
    intro h
    have mem : (below v : 𝓞 L) ∈ (smallIdeal Ω).comap
        ((j.comp (ι)).codRestrict (order Ω) (integral_bound j)) := by
      change ‖j ((ι) (below v : 𝓞 L))‖ < 1
      rw [map_natCast,map_natCast,← map_natCast (algebraMap K Ω),norm_base]
      exact small_prime v
    rw [h,Ideal.mem_bot] at mem
    exact (Nat.cast_ne_zero.mpr (below_prime v).ne_zero) mem

theorem prime_mem (x : 𝓞 L) : x ∈ (primeOf v j).asIdeal ↔ ‖j ((ι) x)‖ < 1 := Iff.rfl

theorem prime_under [Algebra E L]
    (base : ∀ x, j (algebraMap E L x) = algebraMap K Ω (algebraMap E K x)) :
    (primeOf v j).under (𝓞 E) = v := by
  apply asIdeal_injective
  ext x
  change ‖j (algebraMap E L (algebraMap (𝓞 E) E x))‖ < 1 ↔ x ∈ v.asIdeal
  rw [base,norm_base]
  exact FinitePlace.norm_lt_one_iff_mem E v x

theorem prime_unit (d : 𝓞 L) (h : d ∉ (primeOf v j).asIdeal) : ‖j ((ι) d)‖ = 1 :=
  le_antisymm (integral_bound j d) (le_of_not_gt h)

theorem prime_separate {j' : L →+* Ω} {x : L} (h : 1 < ‖j x‖) (k : ‖j' x‖ < 1) :
    primeOf v j ≠ primeOf v j' := by
  intro e
  obtain ⟨a,d,hd|hd⟩ := (primeOf v j).exists_primeCompl_mul_eq_or_mul_eq x
  · have eq := congrArg (fun y => ‖j y‖) hd
    simp only [map_mul,norm_mul,prime_unit v j d.val d.property,mul_one] at eq
    exact h.not_ge (eq.trans_le (integral_bound j a))
  · have out : d.val ∉ (primeOf v j').asIdeal := e ▸
      (show d.val ∉ (primeOf v j).asIdeal from d.property)
    have eq := congrArg (fun y => ‖j' y‖) hd
    simp only [map_mul,norm_mul,prime_unit v j' d.val out] at eq
    exact k.not_ge (eq.symm.trans_le (mul_le_of_le_one_right (norm_nonneg _) (integral_bound j' a)))

end
end ACSP.LocalIndex
