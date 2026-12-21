import ACSP.LocalSquareBound

/-! # Counting real signs and local square classes together -/
namespace ACSP.QuadraticForms
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses FiniteIdeles Filter Hecke
open scoped NumberField.AdeleRing Classical
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]ˣ
local notation "Kᵥ" v:max => HeightOneSpectrum.adicCompletion F v
local notation "ιᵥ" v:max => algebraMap F (HeightOneSpectrum.adicCompletion F v)
variable {S : Set (HeightOneSpectrum (𝓞 F))}

open InfinitePlace

theorem twoWeight_sum [Fintype S] (two : ContainsTwo S) :
    ∑ v : S, twoWeight v.val = Module.finrank ℚ F := by
  let P := Ideal.span {(2:ℤ)}
  have pn : P ≠ ⊥ := by simp [P]
  have pp : P.IsPrime := (Ideal.span_singleton_prime (by decide : (2:ℤ) ≠ 0)).mpr
    (by simpa using Nat.prime_iff_prime_int.mp Nat.prime_two)
  have pm : P.IsMaximal := pp.isMaximal pn
  rw [IsFractionRing.finrank_eq ℤ ℚ (𝓞 F) F,← Ideal.sum_ramification_inertia_eq_finrank P]
  unfold twoWeight
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun v hv => ⟨v.val.asIdeal,v.val.isPrime,
    LocalHamilton.liesOverTwo _ (Finset.mem_filter.mp hv).2⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · exact fun _ _ _ _ e => Subtype.ext (HeightOneSpectrum.asIdeal_injective (congrArg Subtype.val e))
  · intro q _
    have over : q.val.LiesOver P := q.property.2
    let w : Pl := ⟨q.val,q.property.1,Ideal.ne_bot_of_liesOver_of_ne_bot pn q.val⟩
    have hw : (2:𝓞 F) ∈ w.asIdeal := by
      have d : (2:ℤ) ∈ q.val.under ℤ := by
        rw [← (Ideal.liesOver_iff _ _).mp over]
        exact Ideal.subset_span (Set.mem_singleton _)
      rw [Ideal.mem_under,map_ofNat] at d
      exact d
    have mem : w ∈ S := Classical.byContradiction fun h => two w h hw
    exact ⟨⟨w,mem⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩,Subtype.ext rfl⟩
  · exact fun _ _ => Nat.mul_comm _ _

theorem local_signs_bound (fin : S.Finite) (two : ContainsTwo S) :
    Finite (LocalSigns S) ∧
    Nat.card (LocalSigns S) ≤ (2 ^ (Nat.card (InfinitePlace F) + S.ncard)) ^ 2 := by
  let := fin.fintype
  have (v : S) : Finite (Classes (Kᵥ v.val)) := (local_square_bound v.val).1
  refine ⟨inferInstance,?_⟩
  unfold LocalSigns
  rw [Nat.card_prod,Nat.card_fun,real_card,Nat.card_pi]
  have le : (∏ v : S, Nat.card (Classes (Kᵥ v.val))) ≤ ∏ v : S, 2 ^ (2 + twoWeight v.val) :=
    Finset.prod_le_prod (fun v _ => (local_square_bound v.val).2)
  apply (Nat.mul_le_mul_left _ le).trans
  rw [Finset.prod_pow_eq_pow_sum,Finset.sum_add_distrib,twoWeight_sum two,
    Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq,show Nat.card Bool = 2 by simp,← pow_add,← pow_mul,
    Nat.card_eq_fintype_card,card_eq_nrRealPlaces_add_nrComplexPlaces,
    ← card_add_two_mul_card_eq_rank]
  exact le_of_eq (congrArg (fun n : ℕ => (2:ℕ)^n) (by omega))

end
end ACSP.QuadraticForms
