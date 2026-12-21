import ACSP.OrbitFrobenius
import ACSP.WeilCompactOpen

/-! # Lifting arithmetic Frobenius over the rational p-adic field -/
namespace ACSP.LocalInertia
open Filter Topology IsUltrametricDist FiniteIdeles
noncomputable section
attribute [local instance] ACSP.LocalInertia.closureNorm ACSP.LocalInertia.ultra
variable {p : ℕ} [Fact p.Prime]
local notation "Ω" => AlgebraicClosure ℚ_[p]
local notation "G" => Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])
local notation "D" => G × Multiplicative ℤ



open OddDivision

open Arithmetic.FiniteIsometries.AtOdd


theorem padic_fixed_power (b : ℚ_[p]) (h : ‖b‖ ≤ 1) : ‖b-b^p‖ < 1 := by
  let a : ℤ_[p] := ⟨b,h⟩
  have hz : PadicInt.toZMod (a - a ^ p) = 0 := by
    rw [map_sub,map_pow,ZMod.pow_card,sub_self]
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod] at hz
  have near : ‖((a - a ^ p : ℤ_[p]) : ℚ_[p])‖ < 1 := PadicInt.mem_nonunits.mp hz
  rw [PadicInt.coe_sub,PadicInt.coe_pow] at near
  exact near

section
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [CharZero K]
local notation "L" => AlgebraicClosure K
local notation "π" => Ideal.Quotient.mk (smallIdeal L)

theorem lift_absolute_power (small : ‖(p:K)‖ < 1)
    (fix : ∀ b : K, ‖b‖ ≤ 1 → ‖b-b^p‖ < 1) :
    ∃ g : Gal(AlgebraicClosure K/K), ∀ x : AlgebraicClosure K,
      ‖x‖ ≤ 1 → ‖g x - x ^ p‖ < 1 := by
  have : (smallIdeal L).IsMaximal := maximal_small _
  let := Ideal.Quotient.field (smallIdeal L)
  have : CharP (order L ⧸ smallIdeal L) p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    rw [← map_natCast (π)]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change ‖((p : order L) : L)‖ < 1
    rw [Subring.coe_natCast,← map_natCast (algebraMap K L),norm_base]
    exact small
  let f := frobenius (order L ⧸ smallIdeal L) p
  have fixed (x : order L) (h : ∀ g : Gal(AlgebraicClosure K/K), integral_action g x = x) : π x = f (π x) := by
    obtain ⟨b,hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) x.val).mpr
      (fun g => congrArg Subtype.val (h g))
    have le : ‖b‖ ≤ 1 := by rw [← norm_base,hb]; exact x.property
    change π x = (π x)^p
    rw [← map_pow]
    apply Ideal.Quotient.eq.mpr
    change ‖x.val - x.val^p‖ < 1
    rw [← hb,← map_pow,← map_sub,norm_base]
    exact fix b le
  have lc (x : order L) : IsLocallyConstant (fun g : Gal(AlgebraicClosure K/K) => integral_action g x) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    exact fun g => (near_action g x.val).mono fun _ eq => Subtype.ext eq
  obtain ⟨g,hg⟩ := OrbitReduction.simultaneous (integral_action (K := K))
    (fun _ => rfl) (fun _ _ _ => rfl) lc (π) (f.comp (π)) fixed
  refine ⟨g,?_⟩
  intro x hx
  let y : order L := ⟨x,hx⟩
  have eq : π (integral_action g y) = (π y)^p := hg y
  rw [← map_pow] at eq
  exact Ideal.Quotient.eq.mp eq

end

theorem arithmetic_degree_one :
    ∃ z : weil p, z.val.2 = Multiplicative.ofAdd (1 : ℤ) := by
  obtain ⟨g,hg⟩ := lift_absolute_power (K := ℚ_[p]) (p := p) Padic.norm_p_lt_one padic_fixed_power
  have re : realizes p g 1 0 := by
    intro x hx
    rw [pow_zero,pow_one,pow_one]
    exact hg x hx
  exact ⟨⟨(g,Multiplicative.ofAdd (1:ℤ)),1,0,by simp,re⟩,rfl⟩
end
end ACSP.LocalInertia

