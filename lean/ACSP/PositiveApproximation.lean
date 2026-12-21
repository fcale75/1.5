import ACSP.PrimeTopology
import ACSP.SquareClasses

/-!
# Totally positive representatives of every local square class

Near an arbitrary rational element a, use a + (1+a²)pⁿ. This is
positive at every real embedding and tends to a at the chosen prime.
-/
namespace ACSP.Arithmetic
open Topology NumberField IsDedekindDomain Filter Hermitian
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "ι" => algebraMap F (v.adicCompletion F)

theorem positive_approx (U : Set K) (op : IsOpen U) (ne : U.Nonempty) :
    ∃ b : F, ι b ∈ U ∧ ∀ τ : F →+* ℝ, 0 < τ b := by
  obtain ⟨a,ha⟩ := (v.denseRange_algebraMap F).exists_mem_open op ne
  let p := ringChar ((𝓞 F) ⧸ v.asIdeal)
  have prime : p.Prime := CharP.char_is_prime ((𝓞 F) ⧸ v.asIdeal) p
  have mem : (p : 𝓞 F) ∈ v.asIdeal := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_natCast]
    exact CharP.cast_eq_zero ((𝓞 F) ⧸ v.asIdeal) p
  have small : ‖(p : K)‖ < 1 := by
    have h := (FinitePlace.norm_lt_one_iff_mem F v _).mpr mem
    change ‖ι (algebraMap (𝓞 F) F (p : 𝓞 F))‖ < 1 at h
    rwa [map_natCast,map_natCast] at h
  let b := fun n : ℕ => a + (1+a^2)*(p:F)^n
  have lim : Tendsto (fun n => ι (b n)) atTop (𝓝 (ι a)) := by
    have t := tendsto_pow_atTop_nhds_zero_of_norm_lt_one small
    simpa only [b,map_add,map_mul,map_pow,map_natCast,map_one,mul_zero,add_zero] using
      (t.const_mul (1+(ι a)^2)).const_add (ι a)
  obtain ⟨n,hn⟩ := (lim.eventually (op.eventually_mem ha)).exists
  refine ⟨b n,hn,fun τ => ?_⟩
  simp only [b,map_add,map_mul,map_pow,map_one,map_natCast]
  have ge : 1 ≤ (p : ℝ)^n := one_le_pow₀ (by exact_mod_cast prime.one_le)
  nlinarith [sq_nonneg (τ a + 1/2),mul_nonneg (sq_nonneg (τ a)) (sub_nonneg.mpr ge)]

theorem positive_in_class (x : (K)ˣ) :
    ∃ a : F, a ≠ 0 ∧ (∀ τ : F →+* ℝ, 0 < τ a) ∧ ∃ u : (K)ˣ, ι a = x.val * u.val^2 := by
  obtain ⟨U,hU,op,hx⟩ := mem_nhds_iff.mp (LocalPower.square_near x.ne_zero)
  obtain ⟨a,ha,pos⟩ := positive_approx v U op ⟨_,hx⟩
  obtain ⟨u,nu,eq⟩ := hU ha
  have nz : a ≠ 0 := by
    intro zero
    exact mul_ne_zero x.ne_zero (pow_ne_zero 2 nu) (by rw [← eq,zero,map_zero])
  exact ⟨a,nz,pos,Units.mk0 u nu,eq⟩

end
end ACSP.Arithmetic
