import ACSP.TracePairPlace
import Mathlib.NumberTheory.Padics.RingHoms

/-! # A common power of p clearing all local coordinates -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Module Topology NumberField IsDedekindDomain Filter Inversion Sp Sp.Parameter
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical
variable {F J : Type} [Field F] [NumberField F] [Fintype J] [DecidableEq J]
    (v w : OddPlace F)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => FieldAt v
local notation "Kᵥ'" => FieldAt w
local notation "σᵥ" => algebraMap F (FieldAt v)
local notation "σᵥ'" => algebraMap F (FieldAt w)
namespace OddPlace

variable {p : ℕ} [hp : Fact p.Prime]

omit [DecidableEq J] in
theorem rational_parts (x : J → ℚ_[p]) :
    ∃ (n : ℕ) (a : J → ℕ), ∀ i, x i - (a i : ℚ_[p]) / p^n ∈ PadicInt.subring p := by
  have ev : ∀ᶠ n : ℕ in atTop, ∀ i, ‖(p : ℚ_[p])^n * x i‖ < 1 := by
    apply eventually_all.mpr
    intro i
    have lim : Tendsto (fun n : ℕ => (p : ℚ_[p])^n * x i) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).mul_const (x i)
    exact lim.norm.eventually (gt_mem_nhds (by simp))
  obtain ⟨n,hn⟩ := ev.exists
  let z : J → ℤ_[p] := fun i => ⟨_,(hn i).le⟩
  refine ⟨n,fun i => (z i).appr n,fun i => ?_⟩
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n (z i))
  have e := congrArg (fun t : ℤ_[p] => t.val) hy
  simp only [PadicInt.coe_sub,PadicInt.coe_mul,PadicInt.coe_natCast,PadicInt.coe_pow] at e
  have nz : (p : ℚ_[p])^n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have eq : x i - ((z i).appr n : ℚ_[p]) / p^n = y.val := by
    apply mul_left_cancel₀ nz
    rw [mul_sub,mul_div_cancel₀ _ nz]
    exact e
  rw [eq]
  exact y.property

theorem prime_match (w : OddPlace F) (h : (p : 𝓞 F) ∈ w.val.asIdeal) : p = w.p := by
  have eq := Ideal.Quotient.eq_zero_iff_mem.mpr h
  rw [map_natCast,CharP.cast_eq_zero_iff _ w.p] at eq
  exact ((Nat.prime_dvd_prime_iff_eq w.prime hp.out).mp eq).symm

theorem global_integer (odd : Odd p) (a : 𝓞 F) (n : ℕ)
    (h : ∀ t : OddPlace F, p = t.p →
      algebraMap F (FieldAt t) (algebraMap (𝓞 F) F a / (p:F)^n) ∈ ringAt t) :
    algebraMap (𝓞 F) F a / (p:F)^n ∈ (algebraMap (𝓞 F) F).range := by
  apply HeightOneSpectrum.mem_integers_of_valuation_le_one
  intro t
  by_cases ht : (p : 𝓞 F) ∈ t.asIdeal
  · let u : OddPlace F := ⟨t,Residues.odd_of_mem ⟨p,odd⟩ t ht⟩
    rw [← HeightOneSpectrum.adicCompletion.valued_coe F t]
    exact h u (prime_match u ht)
  have hu : t.valuation F (p : F) = 1 := by
    simpa only [map_natCast] using (t.valuation_eq_one_iff_notMem (K := F)).mpr ht
  rw [Valuation.map_div,map_pow,hu,one_pow,div_one]
  exact t.valuation_le_one a

end OddPlace

end
end ACSP.Arithmetic.HamiltonSplit

