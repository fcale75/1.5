import ACSP.CompletedIntegers

/-! The residue field and valuation of the completed local ring. -/
namespace ACSP.LocalHamilton
noncomputable section
open Topology Filter
open ACSP NumberField IsDedekindDomain HeightOneSpectrum IsLocalRing IsDiscreteValuationRing
open scoped WithZero
variable {F : Type} [Field F] [NumberField F] (v : Balls.Place F)
local notation "O" => (v.adicCompletionIntegers F)
local notation "L" => (v.adicCompletion F)

def reduce : 𝓞 F →+* ResidueField O := (residue O).comp (algebraMap (𝓞 F) O)

theorem reduce_zero (a : 𝓞 F) : reduce v a = 0 ↔ a ∈ v.asIdeal := by
  rw [reduce,RingHom.comp_apply,small,valued_integer,intValuation_lt_one_iff_mem]

theorem reduce_onto : Function.Surjective (reduce v) := by
  intro b
  obtain ⟨x,rfl⟩ := residue_surjective b
  let ι := algebraMap F L
  obtain ⟨y,hy⟩ := (denseRange_algebraMap F v).exists_dist_lt x.val zero_lt_one
  rw [dist_comm, dist_eq_norm] at hy
  have m : Valued.v (ι y - x.val) < 1 := Valued.toNormedField.norm_lt_one_iff.mp hy
  have base (t : F) : Valued.v (ι t) = v.valuation F t := by
    rw [algebraMap_adicCompletion]
    exact adicCompletion.valued_coe F v _
  have bd : v.valuation F y ≤ 1 := by
    rw [← base]
    exact (show Valued.v (ι y) ≤ max (Valued.v (ι y - x.val)) (Valued.v x.val) by
      simpa only [sub_add_cancel] using Valued.v.map_add (ι y - x.val) x.val).trans
      (max_le m.le x.property)
  obtain ⟨a,ha⟩ := v.exists_valuation_sub_lt_of_integer bd 1
  rw [← base,map_sub] at ha
  refine ⟨a,sub_eq_zero.mp ?_⟩
  rw [reduce,RingHom.comp_apply,← map_sub,small]
  change Valued.v ((algebraMap (𝓞 F) O a).val - x.val) < 1
  have e : (algebraMap (𝓞 F) O a).val = ι (algebraMap (𝓞 F) F a) := by
    rw [algebraMap_adicCompletionIntegers_apply]
    rfl
  rw [e,← sub_add_sub_cancel _ (ι y) x.val]
  exact lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt ha m)

def residueEquiv : (𝓞 F ⧸ v.asIdeal) ≃+* ResidueField O :=
  (Ideal.quotEquivOfEq (show v.asIdeal = RingHom.ker (reduce v) from
    Ideal.ext fun a => (reduce_zero v a).symm)).trans
    (RingHom.quotientKerEquivOfSurjective (reduce_onto v))

theorem residue_card : Nat.card (ResidueField O) = Ideal.absNorm v.asIdeal :=
  (Nat.card_congr (residueEquiv v).toEquiv).symm

theorem order_of_integer {a : 𝓞 F} (ha : a ≠ 0) :
    (addVal O (algebraMap (𝓞 F) O a)).toNat = multiplicity v.asIdeal (Ideal.span {a}) := by
  suffices h : addVal O (algebraMap (𝓞 F) O a) =
      ↑(multiplicity v.asIdeal (Ideal.span {a})) by rw [h,ENat.toNat_natCast]
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  have test (x : O) : (n:ℕ∞) ≤ addVal O x ↔ x ∈ maximalIdeal O ^ n := by
    obtain ⟨π,hπ⟩ := exists_irreducible O
    rw [hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton,
      ← addVal_le_iff_dvd,hπ.addVal_pow]
  rw [test,power,valued_integer,v.intValuation_eq_exp_neg_multiplicity ha,WithZero.exp_le_exp,
    neg_le_neg_iff,Int.ofNat_le,ENat.natCast_le_natCast]

open scoped Quaternion

omit [NumberField F] in
theorem liesOverTwo (v : HeightOneSpectrum (𝓞 F)) (hv : (2 : 𝓞 F) ∈ v.asIdeal) :
    v.asIdeal.LiesOver (Ideal.span {(2:ℤ)}) := by
  let p := Ideal.span {(2:ℤ)}
  have hp : p.IsPrime := (Ideal.span_singleton_prime (by decide : (2:ℤ) ≠ 0)).mpr
    (by simpa using Nat.prime_iff_prime_int.mp Nat.prime_two)
  have ne : p ≠ ⊥ := by simp [p]
  rw [Ideal.liesOver_iff]
  apply (hp.isMaximal ne).eq_of_le (Ideal.IsPrime.ne_top inferInstance)
  rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_under,map_ofNat]
  exact hv

theorem local_data (hv : (2 : 𝓞 F) ∈ v.asIdeal) :
    Nat.card (ResidueField O) = 2 ^ v.asIdeal.inertiaDeg ℤ ∧
    (addVal O 2).toNat = v.asIdeal.ramificationIdx ℤ := by
  let _ := liesOverTwo v hv
  let p := Ideal.span {(2:ℤ)}
  constructor
  · have two : Ideal.absNorm p = 2 := by
      simp [p]
    rw [residue_card,← Ideal.absNorm_pow_inertiaDeg p v.asIdeal,two]
  have eq : p.map (algebraMap ℤ (𝓞 F)) = Ideal.span {(2:𝓞 F)} := by
    rw [Ideal.map_span,Set.image_singleton,map_ofNat]
  have ne : p.map (algebraMap ℤ (𝓞 F)) ≠ ⊥ := by rw [eq]; simp
  have h := order_of_integer v (two_ne_zero : (2:𝓞 F) ≠ 0)
  rw [map_ofNat] at h
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity p v.asIdeal ne,eq,h]

theorem at_place :
    NoZeroDivisors ℍ[L,-1,-1] ↔ (2 : 𝓞 F) ∈ v.asIdeal ∧
      Odd (v.asIdeal.inertiaDeg ℤ * v.asIdeal.ramificationIdx ℤ) := by
  have : CharZero L := (RingHom.charZero_iff (algebraMap F L).injective).mp inferInstance
  have : CharZero O := (algebraMap O L).charZero
  have := henselian v
  have := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have := Finite.of_equiv _ (residueEquiv v).toEquiv
  have two : (2 : ResidueField O) = 0 ↔ (2 : 𝓞 F) ∈ v.asIdeal := by
    simpa only [map_ofNat] using reduce_zero v 2
  by_cases hv : (2 : 𝓞 F) ∈ v.asIdeal
  · have : CharP (ResidueField O) 2 :=
      (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using two.mpr hv)
    obtain ⟨card,e⟩ := local_data v hv
    rw [at_two O L card,e,and_iff_right hv]
  have := Fintype.ofFinite (ResidueField O)
  obtain ⟨_,prime,_⟩ := FiniteField.card (ResidueField O) (ringChar (ResidueField O))
  let _ : NeZero (ringChar (ResidueField O)) := ⟨prime.ne_zero⟩
  have split := away_two O L (ringChar (ResidueField O)) (mt two.mp hv)
  simp only [split,hv,false_and]

end
end ACSP.LocalHamilton
