import ACSP.LocalCyclotomicUnits

/-! # An inertia element with p-power period fixes the leading residue -/
namespace ACSP.LocalInertia
open Filter Topology IsUltrametricDist FiniteIdeles
noncomputable section
attribute [local instance] ACSP.LocalInertia.closureNorm ACSP.LocalInertia.ultra
variable {p : ℕ} [Fact p.Prime]
local notation "Ω" => AlgebraicClosure ℚ_[p]
local notation "G" => Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])
local notation "D" => G × Multiplicative ℤ


open OddDivision Arithmetic.FiniteIsometries.AtOdd

theorem leading_residue {g : G} (hg : g ∈ inertia ℚ_[p]) {x : Ω} (hx : x ≠ 0)
    {a : ℕ} (fix : (g^(p^a)) x = x) : ‖g x - x‖ < ‖x‖ := by
  let m := smallIdeal Ω
  have : m.IsMaximal := maximal_small _
  let := Ideal.Quotient.field m
  let k := order Ω ⧸ m
  let π := Ideal.Quotient.mk m
  have : CharP k p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    rw [← map_natCast π]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change ‖((p : order Ω).val)‖ < 1
    rw [Subring.coe_natCast,← map_natCast (algebraMap ℚ_[p] Ω),norm_base]
    exact Padic.norm_p_lt_one
  let u : G → order Ω := fun h => ⟨h x / x,by
    change ‖h x / x‖ ≤ 1
    rw [norm_div,norm_act,div_self (norm_ne_zero_iff.mpr hx)]⟩
  have mul (h : G) : π (u (g*h)) = π (u h) * π (u g) := by
    let t : order Ω := ⟨g (u h).val,(norm_act g _).trans_le (u h).property⟩
    have eq : π t = π (u h) := Ideal.Quotient.eq.mpr (hg _ (u h).property)
    have e : u (g*h) = t * u g := by
      apply Subtype.ext
      change g (h x) / x = g (h x / x) * (g x / x)
      rw [map_div₀,← mul_div_assoc,div_mul_cancel₀ _ ((map_ne_zero_iff _ g.injective).mpr hx)]
    rw [e,map_mul,eq]
  have pow (n : ℕ) : π (u (g^n)) = π (u g) ^ n := by
    induction n with
    | zero =>
      have e : u 1 = 1 := Subtype.ext (div_self hx)
      rw [pow_zero,pow_zero,e,map_one]
    | succ n ih => rw [pow_succ',mul,ih,pow_succ]
  have e : u (g^(p^a)) = 1 := Subtype.ext (by
    change (g^(p^a)) x / x = 1
    rw [fix,div_self hx])
  have r : π (u g) - 1 = 0 := by
    apply eq_zero_of_pow_eq_zero (n := p^a)
    rw [sub_pow_char_pow,← pow,e,map_one,one_pow,sub_self]
  have lt : ‖g x / x - 1‖ < 1 := Ideal.Quotient.eq.mp
    (show π (u g) = π 1 from (sub_eq_zero.mp r).trans (map_one π).symm)
  rw [div_sub_one hx,norm_div,div_lt_one (norm_pos_iff.mpr hx)] at lt
  exact lt

theorem finite_period (s : Finset Ω) :
    ∃ m : ℕ, ¬ p ∣ m ∧ ∀ g ∈ inertia ℚ_[p], ∀ x ∈ s, x ≠ 0 →
      ‖(g^m) x - x‖ < ‖x‖ := by
  let S := {g : G | ∀ x ∈ s, g x = x}
  have near : S ∈ 𝓝 (1:G) :=
    (eventually_all_finite s.finite_toSet).mpr (fun x _ => near_action (1:G) x)
  obtain ⟨E,hE,sub⟩ := (krullTopology_mem_nhds_one_iff _ _ _).mp near
  have op := (InfiniteGalois.isOpen_iff_finite E).mpr hE
  have : Finite (G ⧸ E.fixingSubgroup) := Subgroup.quotient_finite_of_isOpen _ op
  have pos : E.fixingSubgroup.index ≠ 0 := Nat.card_pos.ne'
  obtain ⟨a,m,hm,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.factorial_pos E.fixingSubgroup.index).ne' p (Fact.out : p.Prime).ne_one
  refine ⟨m,hm,fun g hg x mem ne => leading_residue ((inertia ℚ_[p]).pow_mem hg m) ne (a := a) ?_⟩
  rw [← pow_mul,mul_comm,← eq]
  exact sub (Subgroup.pow_mem_of_index_ne_zero_of_dvd pos g
    (fun _ h le => Nat.dvd_factorial h le)) x mem

end
end ACSP.LocalInertia
