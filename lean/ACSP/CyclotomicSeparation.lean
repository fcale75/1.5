import ACSP.LocalCyclotomicUnits
import ACSP.RationalPrimePlace

/-! # Distinct roots of unity of order prime to the residue characteristic have distinct reductions -/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain HeightOneSpectrum Filter Topology Hermitian
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero LocalInertia.closureNorm
  LocalInertia.ultra
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]
open IsUltrametricDist
namespace RationalPlace
variable (v : HeightOneSpectrum (𝓞 F))
local notation "Kᵥ" => v.adicCompletion F


variable {L : Type} [NormedField L] [IsUltrametricDist L] {m : ℕ} {x y : L}

omit [IsUltrametricDist L] in
theorem unit_norm (ne : m ≠ 0) (hx : x^m = 1) : ‖x‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) ne).mp (by rw [← norm_pow,hx,norm_one])

theorem separate (unit : ‖(m:L)‖ = 1) (hx : x^m = 1) (hy : y^m = 1)
    (near : ‖x-y‖ < 1) : x = y := by
  have ne : m ≠ 0 := fun h => by simp [h] at unit
  let z := x/y
  have hz : z^m = 1 := by rw [show z = x/y from rfl,div_pow,hx,hy,div_one]
  have yn := unit_norm ne hy
  have ynz : y ≠ 0 := norm_pos_iff.mp (yn.symm ▸ zero_lt_one)
  have close : ‖z-1‖ < 1 := by
    unfold z
    rwa [div_sub_one ynz,norm_div,yn,div_one]
  have bound (n : ℕ) : ‖(∑ i ∈ Finset.range n, z^i) - n‖ < 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,Nat.cast_succ,add_sub_add_comm]
      refine (norm_add_le_max _ _).trans_lt (max_lt ih ?_)
      simpa only [one_pow] using LocalInertia.near_power (unit_norm ne hz).le norm_one.le close n
  by_contra h
  have zero : (∑ i ∈ Finset.range m, z^i) = 0 := by
    have e := geom_sum_mul z m
    rw [hz,sub_self] at e
    exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr (mt (div_eq_one_iff_eq ynz).mp h))
  have small := bound m
  rw [zero,zero_sub,norm_neg,unit] at small
  exact lt_irrefl _ small

theorem power_value {p : ℕ} [Fact p.Prime] (g : Galois F) (a : ℕ)
    (h : ∀ n : ℕ, ∀ x : AlgebraicClosure F, x ^ p ^ n = 1 → g x = x ^ a) :
    (LocalInertia.powerCharacter F p g).val = (a : ℤ_[p]) := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  obtain ⟨x,hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) (p ^ n)
  have e : x ^ ((LocalInertia.powerCharacter F p g).val.toZModPow n).val = x ^ a :=
    (cyclotomicCharacter.spec p
      (MulSemiringAction.toRingAut (Galois F) (AlgebraicClosure F) g) x hx.pow_eq_one).symm.trans
        (h n x hx.pow_eq_one)
  rw [map_natCast]
  apply ZMod.val_injective
  apply hx.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [e,ZMod.val_natCast]
  exact (pow_mod_orderOf x a).symm.trans (by rw [hx.eq_orderOf])

end RationalPlace
end
end ACSP.FiniteIdeles
