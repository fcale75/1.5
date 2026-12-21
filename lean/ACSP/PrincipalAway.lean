import ACSP.NumberFieldSelmer

/-! # Principal divisors away from a finite set -/
namespace ACSP.SquareClasses
noncomputable section

open NumberField FractionalIdeal IsDedekindDomain Filter
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Ideals" => (FractionalIdeal (𝓞 K)⁰ K)ˣ
local notation "P" => toPrincipalIdeal (𝓞 K) K

/-- The sign convention agrees with valuationOfNeZero. -/
def ord (v : Pl) (x : Kˣ) : ℤ := (v.valuationOfNeZero x).toAdd

theorem ord_eq (v : Pl) (x : Kˣ) : ord v x = 0 ↔ v.valuationOfNeZero x = 1 :=
  Multiplicative.toAdd.injective.eq_iff' (toAdd_one (α := ℤ))

theorem ord_support (x : Kˣ) : ∀ᶠ v : Pl in cofinite, ord v x = 0 := by
  filter_upwards [finite_factors ((P) x).val] with v h
  rw [principal_count,neg_eq_zero] at h
  exact h

private theorem finite_classes : Finite ((Ideals) ⧸ (P).range) :=
  Finite.of_surjective (ClassGroup.equiv (R := 𝓞 K) K) (ClassGroup.equiv K).surjective

theorem only_prime (v : Pl) : ∃ x : Kˣ, ord v x ≠ 0 ∧ ∀ w : Pl, w ≠ v → ord w x = 0 := by
  classical
  have := finite_classes (K := K)
  let n := Nat.card ((Ideals) ⧸ (P).range)
  have hn : 0 < n := Nat.card_pos
  let J : Ideals := Units.mk0 _ (coeIdeal_ne_zero.mpr v.ne_bot)
  have mem : J^n ∈ (P).range := by
    apply (QuotientGroup.eq_one_iff _).mp
    rw [QuotientGroup.mk_pow]
    exact pow_card_eq_one'
  obtain ⟨x,hx⟩ := mem
  have eq (w : Pl) : -ord w x = (n:ℤ) * (if v = w then 1 else 0) := by
    unfold ord
    rw [← principal_count,hx,Units.val_pow_eq_pow_val,count_pow]
    exact congrArg ((n:ℤ) * ·) (count_maximal K w v)
  refine ⟨x,fun z => ?_,fun w ne => ?_⟩
  · have h := eq v
    simp [z] at h
    omega
  simpa [ne.symm] using eq w

def PrincipalAway (S : Set (HeightOneSpectrum (𝓞 K))) : Prop :=
  ∀ d : Pl → ℤ, (∀ᶠ v in cofinite, d v = 0) → ∃ x : Kˣ, ∀ v ∉ S, ord v x = d v

theorem PrincipalAway.mono {S T : Set (HeightOneSpectrum (𝓞 K))}
    (h : PrincipalAway S) (sub : S ⊆ T) : PrincipalAway T := by
  intro d hd
  obtain ⟨x,hx⟩ := h d hd
  exact ⟨x,fun v hv => hx v (mt (@sub v) hv)⟩

/-- Put the supports of representatives of all ideal classes into S. -/
theorem exists_principal_away :
    ∃ S : Set (HeightOneSpectrum (𝓞 K)), S.Finite ∧ PrincipalAway S := by
  have := finite_classes (K := K)
  let q := QuotientGroup.mk' (P).range
  choose r hr using (QuotientGroup.mk'_surjective (P).range)
  have fin : ∀ᶠ v : Pl in cofinite, ∀ c, count K v (r c).val = 0 :=
    eventually_all.mpr fun _ => finite_factors _
  refine ⟨_,eventually_cofinite.mp fin,?_⟩
  intro d hd
  let J : Ideals := Units.mk0 (∏ᶠ v : Pl, (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K)^(-d v))
    (finprod_ne_zero fun v => zpow_ne_zero _ (coeIdeal_ne_zero.mpr v.ne_bot))
  obtain ⟨x,hx⟩ := QuotientGroup.eq.mp (show q (r (q J)) = q J from hr _)
  refine ⟨x,fun v hv => ?_⟩
  have zero : count K v (r (q J)).val = 0 := not_not.mp hv (q J)
  have exp : count K v J.val = -d v :=
    count_finprod K v (fun w => -d w) (hd.mono fun _ h => by simp [h])
  have eq := principal_count x v
  rw [hx,Units.val_mul,Units.val_inv_eq_inv_val,
    count_mul K v (inv_ne_zero (r (q J)).ne_zero) J.ne_zero,count_inv,zero,exp,
    neg_zero,zero_add] at eq
  exact (neg_injective eq).symm

end
end ACSP.SquareClasses

