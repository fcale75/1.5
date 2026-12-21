import ACSP.PrimeComparison
import ACSP.HigherDegreePrimes

/-! # Chebotarev on the degree-one primes alone -/
namespace ACSP.Counting
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ideals" => Ideal (𝓞 F)
open ACSP.Arithmetic.FiniteIsometries ACSP.Arithmetic.FiniteIsometries.AtOdd


open FiniteIdeles TwoLines

variable {frob : HeightOneSpectrum (𝓞 F) → Galois F}

theorem Chebotarev.degree_one_class (ch : (byNorm F).Chebotarev frob)
    {H : Type} [Group H] [Finite H] (p : Galois F →* H) (onto : Function.Surjective p)
    (lc : IsLocallyConstant p) (g : H) {S : Set ℕ} (fin : S.Finite) :
    ∃ v : Pl, degreeOne v ∧ below v ∉ S ∧ IsConj (p (frob v)) g := by
  let B : Set H := {x | ¬ IsConj x g}
  have stable : ∀ x y, IsConj x y → x ∈ B → y ∈ B := fun _ _ a b c => b (a.trans c)
  have s : B ⊂ Set.univ := (Set.ssubset_iff_of_subset (Set.subset_univ B)).mpr
    ⟨g,Set.mem_univ _,fun b => b (IsConj.refl g)⟩
  have lt : (Nat.card B : ℝ) < Nat.card H := by
    rw [Nat.card_coe_set_eq,← Set.ncard_univ H]
    exact Nat.cast_lt.mpr (Set.ncard_lt_ncard s)
  have pos : 0 < (Nat.card H : ℝ) := by exact_mod_cast Nat.card_pos
  obtain ⟨δ,hδ,small⟩ := exists_between ((div_lt_one pos).mpr lt)
  have upper := ch p onto lc B stable δ ((div_lt_iff₀ pos).mp hδ)
  let A : Set Pl := {v | p (frob v) ∈ B}
  have lower : ∀ᶠ n in atTop, (1-δ) * (byNorm F).total n ≤ (byNorm F).count n Aᶜ := by
    filter_upwards [upper] with n hn
    change (byNorm F).count n A ≤ _ at hn
    have sum : (byNorm F).count n A + (byNorm F).count n Aᶜ = (byNorm F).total n := by
      unfold count
      rw [← Nat.cast_add]
      have h := Finset.card_filter_add_card_filter_not (s := bounded F n) (· ∈ A)
      apply congrArg (Nat.cast (R := ℝ))
      refine Eq.trans ?_ h
      congr 2 <;> ext v <;> simp [byNorm]
    linarith
  obtain ⟨M,bound⟩ := outside_degree_one (F := F) fin
  by_contra bad
  refine lower_density_diverges (sub_pos.mpr small) lower (M := M) fun T sub =>
    bound T (fun v hv h => ?_)
  exact bad ⟨v,h.1,h.2,not_not.mp (sub v hv)⟩

theorem Chebotarev.degree_one_dense (ch : (byNorm F).Chebotarev frob) :
    DegreeOneDense frob {v | degreeOne v} below := by
  intro S fin g
  apply mem_closure_iff.mpr
  intro V op hg
  have near : (1 : Galois F) ∈ (fun x => g*x) ⁻¹' V := by
    change g*1 ∈ V
    rwa [mul_one]
  obtain ⟨N,sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (op.preimage (continuous_const.mul continuous_id)) near
  let K := N.toOpenSubgroup.toSubgroup
  have : K.Normal := N.isNormal'
  have : Finite (Galois F ⧸ K) := K.quotient_finite_of_isOpen N.toOpenSubgroup.isOpen
  let _ : DiscreteTopology (Galois F ⧸ K) := QuotientGroup.discreteTopology N.toOpenSubgroup.isOpen
  let p := QuotientGroup.mk' K
  have lc : IsLocallyConstant p :=
    (IsLocallyConstant.of_discrete id).comp_continuous (show Continuous p from QuotientGroup.continuous_mk)
  have onto := QuotientGroup.mk'_surjective K
  obtain ⟨v,hv,out,conj⟩ := ch.degree_one_class p onto lc (p g) fin
  obtain ⟨a,ha⟩ := isConj_iff.mp conj
  obtain ⟨b,hb⟩ := onto a
  let x := b * frob v * b⁻¹
  have eq : p x = p g := by unfold x; rw [map_mul,map_mul,map_inv,hb]; exact ha
  have hit : g * (g⁻¹*x) ∈ V := sub ((QuotientGroup.eq.mp eq.symm) : g⁻¹*x ∈ K)
  rw [mul_inv_cancel_left] at hit
  exact ⟨x,hit,v,hv,out,(isConj_iff.mpr ⟨b,rfl⟩).symm⟩

end
end ACSP.Counting
