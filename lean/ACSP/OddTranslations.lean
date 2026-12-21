import ACSP.HamiltonDenominators

/-!
# Translation vectors modulo the integral lattices

For odd j the images of a/j at the primes dividing j determine
the residue of a modulo j. This gives a supply of distinct weights
without counting torsion points of the abelian variety.
-/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian NumberField IsDedekindDomain HeightOneSpectrum Inversion Sp Module
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
open scoped Classical
variable {F I : Type} [Field F] [NumberField F]

namespace Residues
variable (j : OddIndex)

abbrev RingAt (F : Type) [Field F] [NumberField F] (j : OddIndex) :=
  (𝓞 F) ⧸ Ideal.span {(j.n : 𝓞 F)}

theorem size : Nat.card (RingAt F j) = j.n ^ finrank ℚ F := by
  change Ideal.absNorm (Ideal.span {(j.n : 𝓞 F)}) = _
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]

theorem vector_size [Fintype I] :
    Nat.card (Vec I (RingAt F j)) = j.n ^ (2 * (finrank ℚ F * Fintype.card I)) := by
  rw [Vec,Nat.card_fun, size, Nat.card_eq_fintype_card, Fintype.card_sum, ← pow_mul]
  congr 1
  ring

omit [NumberField F] in
theorem odd_of_mem (v : HeightOneSpectrum (𝓞 F)) (h : (j.n : 𝓞 F) ∈ v.asIdeal) :
    (2 : 𝓞 F) ∉ v.asIdeal := by
  intro e
  obtain ⟨n,hn⟩ := j.odd
  rw [hn,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h
  have one := v.asIdeal.sub_mem h (v.asIdeal.mul_mem_right (n : 𝓞 F) e)
  rw [add_sub_cancel_left] at one
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr one)

theorem finite_places (F : Type) [Field F] [NumberField F] :
    ∃ s : Finset (OddPlace F), ∀ v : OddPlace F, (j.n : 𝓞 F) ∈ v.val.asIdeal → v ∈ s := by
  have nz : Ideal.span {(j.n : 𝓞 F)} ≠ 0 := by
    change Ideal.span {(j.n : 𝓞 F)} ≠ ⊥
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr j.nz
  have fin := (Ideal.finite_factors nz).preimage
    (Subtype.val_injective (p := fun v : HeightOneSpectrum (𝓞 F) => (2 : 𝓞 F) ∉ v.asIdeal)).injOn
  refine ⟨fin.toFinset,fun v hv => fin.mem_toFinset.mpr ?_⟩
  change v.val.asIdeal ∣ Ideal.span {(j.n : 𝓞 F)}
  rwa [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]

def localValue (x : RingAt F j) (v : OddPlace F) : FieldAt v :=
  algebraMap F (FieldAt v) (algebraMap (𝓞 F) F x.out / j.n)

theorem recover (x y : RingAt F j)
    (h : ∀ v : OddPlace F, (j.n : 𝓞 F) ∈ v.val.asIdeal →
      localValue j x v - localValue j y v ∈ ringAt v) : x = y := by
  let a := x.out - y.out
  have mem : algebraMap (𝓞 F) F a / j.n ∈ (algebraMap (𝓞 F) F).range := by
    apply mem_integers_of_valuation_le_one
    intro v
    by_cases hv : (j.n : 𝓞 F) ∈ v.asIdeal
    · let w : OddPlace F := ⟨v,odd_of_mem j v hv⟩
      rw [← adicCompletion.valued_coe F v]
      change algebraMap F (FieldAt w) (algebraMap (𝓞 F) F a / j.n) ∈ ringAt w
      rw [show a = x.out - y.out from rfl,map_sub,sub_div,map_sub]
      exact h w hv
    have e : v.valuation F (j.n : F) = 1 := by
      simpa only [map_natCast] using (valuation_eq_one_iff_notMem (K := F) v).mpr hv
    rw [Valuation.map_div,e,div_one]
    exact v.valuation_le_one a
  obtain ⟨b,hb⟩ := mem
  have e : x.out - y.out ∈ Ideal.span {(j.n : 𝓞 F)} := by
    apply Ideal.mem_span_singleton.mpr
    refine ⟨b,?_⟩
    apply IsFractionRing.injective (𝓞 F) F
    rw [map_mul,map_natCast,hb,mul_div_cancel₀ _ j.cast_ne]
  exact (Ideal.Quotient.mk_out x).symm.trans
    ((Ideal.Quotient.eq.mpr e).trans (Ideal.Quotient.mk_out y))

def vector (x : Vec I (RingAt F j)) (v : OddPlace F) : Vec I (FieldAt v) :=
  fun i => localValue j (x i) v

theorem domain (x : Vec I (RingAt F j)) (v : OddPlace F) :
    vector j x v ∈ j.domain (ringAt v) := by
  intro i
  change j.n • localValue j (x i) v ∈ ringAt v
  rw [nsmul_eq_mul,localValue, map_div₀,map_natCast,mul_div_cancel₀ _ j.cast_ne]
  exact coe_algebraMap_mem (𝓞 F) F v.val (x i).out

end Residues
end
end ACSP.Arithmetic.HamiltonSplit
