import ACSP.EmbeddingPrime
import ACSP.AwayFromLevel
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# Counting prime ideals by absolute norm

The denominator counts all nonzero prime ideals. Deleting finitely
many exceptional places changes only the numerator.
-/
namespace ACSP.Counting
open NumberField IsDedekindDomain Filter Auxiliary
noncomputable section
variable (F : Type) [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)

theorem unbounded_norm (n : ℕ) : ∃ v : Pl, n < Ideal.absNorm v.asIdeal := by
  obtain ⟨p,pr,hp,⟨f⟩⟩ := large_embedding F n
  let v := EmbeddingPrime.place f.toRingHom
  have pos : 0 < Ideal.absNorm v.asIdeal :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
  exact ⟨v,hp.trans_le (Nat.le_of_dvd pos
    ((EmbeddingPrime.nat_mem f.toRingHom _).mp (Ideal.absNorm_mem v.asIdeal)))⟩

theorem infinite_primes : Infinite Pl := by
  constructor
  intro fin
  obtain ⟨b,hb⟩ := (Set.finite_range (fun v : Pl => Ideal.absNorm v.asIdeal)).bddAbove
  obtain ⟨v,hv⟩ := unbounded_norm F b
  exact hv.not_ge (hb ⟨v,rfl⟩)

theorem bounded_finite (n : ℕ) : {v : Pl | Ideal.absNorm v.asIdeal ≤ n}.Finite :=
  (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) n).preimage
    HeightOneSpectrum.asIdeal_injective.injOn

def bounded (n : ℕ) : Finset Pl := (bounded_finite F n).toFinset

theorem grows_by_norm : Tendsto (fun n => (bounded F n).card) atTop atTop := by
  have := infinite_primes F
  apply tendsto_atTop.2
  intro n
  obtain ⟨S,rfl⟩ := Infinite.exists_subset_card_eq (Pl) n
  let f := fun v : Pl => Ideal.absNorm v.asIdeal
  filter_upwards [eventually_ge_atTop (S.sup f)] with m hm
  apply Finset.card_le_card
  intro v hv
  exact (bounded_finite F m).mem_toFinset.mpr ((Finset.le_sup (f := f) hv).trans hm)

def byNorm : Counting Pl where
  places := bounded F
  total n := (bounded F n).card
  grows := grows_by_norm F

theorem positive_all : (byNorm F).Positive Set.univ := by
  refine ⟨1/2,by norm_num,Eventually.frequently ?_⟩
  filter_upwards [(byNorm F).grows.eventually (eventually_gt_atTop 0)] with n hn
  have h : 0 < ((byNorm F).total n : ℝ) := by exact_mod_cast hn
  have e : (byNorm F).count n Set.univ = ((byNorm F).total n : ℝ) := by
    simp [count,byNorm]
  rw [e]
  linarith

theorem positive_after {A : Set Pl} (cof : A ∈ cofinite) :
    ((byNorm F).restrict A).Positive Set.univ :=
  (positive_all F).restrict (mem_cofinite.mp cof)

end
end ACSP.Counting
