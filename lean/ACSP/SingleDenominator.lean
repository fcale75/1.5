import ACSP.PrimeTopology
import ACSP.SpecialPerfect
import ACSP.CompletedIntegers
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Topology.Instances.Matrix

/-!
# Approximation at one place with no other denominators

A power of the chosen prime ideal is principal. Its generator
can therefore clear a denominator locally without affecting any
other prime.
-/
namespace ACSP.Arithmetic.SplitApprox
open Topology NumberField IsDedekindDomain Filter Hermitian HeightOneSpectrum
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "K" => v.adicCompletion F
local notation "ι" => algebraMap F (v.adicCompletion F)

theorem prime_power :
    ∃ b : 𝓞 F, b ≠ 0 ∧ b ∈ v.asIdeal ∧ ∀ w : Pl, w ≠ v → b ∉ w.asIdeal := by
  let h := mem_nonZeroDivisors_of_ne_zero (show v.asIdeal ≠ 0 from v.ne_bot)
  let m := Nat.card (ClassGroup (𝓞 F))
  have pos : m ≠ 0 := Nat.card_pos.ne'
  have princ : (v.asIdeal^m).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff (pow_mem h m),← SubmonoidClass.mk_pow,map_pow]
    · exact pow_card_eq_one'
    · exact h
  obtain ⟨b,e⟩ := princ.principal
  have eq : v.asIdeal^m = Ideal.span {b} := e
  refine ⟨b,?_,Ideal.pow_le_self pos (show b ∈ v.asIdeal^m by rw [eq]; exact Ideal.subset_span rfl),?_⟩
  · intro z
    exact pow_ne_zero m (show v.asIdeal ≠ 0 from v.ne_bot) (eq.trans (Ideal.span_singleton_eq_bot.mpr z))
  intro w ne hw
  have sub : v.asIdeal^m ≤ w.asIdeal := eq ▸ (Ideal.span_singleton_le_iff_mem _).mpr hw
  have le : v.asIdeal ≤ w.asIdeal := fun x hx =>
    w.isPrime.mem_of_pow_mem m (sub (Ideal.pow_mem_pow hx m))
  exact ne (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top le).symm)

theorem denominator :
    ∃ b : F, b ≠ 0 ∧ ‖(ι) b‖ < 1 ∧ ∀ w : Pl, w ≠ v →
      algebraMap F (w.adicCompletion F) b⁻¹ ∈ w.adicCompletionIntegers F := by
  obtain ⟨a,na,ha,away⟩ := prime_power v
  refine ⟨algebraMap (𝓞 F) F a,
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr na,
    (FinitePlace.norm_lt_one_iff_mem F v _).mpr ha,?_⟩
  intro w ne
  rw [map_inv₀]
  have h : 1 ≤ ‖algebraMap F (w.adicCompletion F) (algebraMap (𝓞 F) F a)‖ :=
    le_of_not_gt (fun e => away w ne ((FinitePlace.norm_lt_one_iff_mem F w a).mp e))
  change Valued.v (algebraMap F (w.adicCompletion F) (algebraMap (𝓞 F) F a))⁻¹ ≤ 1
  apply Valued.toNormedField.norm_le_one_iff.mp
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ h

theorem integral_approx {x : F} (hx : ‖(ι) x‖ ≤ 1) {δ : F} (ne : δ ≠ 0) :
    ∃ y : 𝓞 F, ‖(ι) (algebraMap (𝓞 F) F y - x)‖ < ‖(ι) δ‖ := by
  have eq (z : F) : Valued.v ((ι) z) = v.valuation F z := by
    rw [algebraMap_adicCompletion]
    exact adicCompletion.valued_coe F v _
  have h : v.valuation F x ≤ 1 := by
    rw [← eq]
    exact Valued.toNormedField.norm_le_one_iff.mp hx
  let u := Units.mk0 (v.valuation F δ) ((map_ne_zero _).mpr ne)
  obtain ⟨y,hy⟩ := v.exists_valuation_sub_lt_of_integer h u
  refine ⟨y,?_⟩
  rw [Valued.toNormedField.norm_lt_iff,eq,eq]
  exact hy

theorem scalar (U : Set K) (op : IsOpen U) (nonempty : U.Nonempty) :
    ∃ y : F, (ι) y ∈ U ∧ ∀ w : Pl, w ≠ v →
      algebraMap F (w.adicCompletion F) y ∈ w.adicCompletionIntegers F := by
  obtain ⟨x,hx⟩ := (v.denseRange_algebraMap F).exists_mem_open op nonempty
  obtain ⟨b,nz,small,away⟩ := denominator v
  obtain ⟨ε,pos,sub⟩ := Metric.isOpen_iff.mp op _ hx
  have lim := tendsto_pow_atTop_nhds_zero_of_norm_lt_one small
  obtain ⟨m,hm⟩ := (lim.eventually (Metric.ball_mem_nhds 0 pos)).exists
  rw [dist_zero_right] at hm
  have lim' : Tendsto (fun n : ℕ => (ι) (x*b^n)) atTop (𝓝 0) := by
    simpa only [map_mul,map_pow,mul_zero] using lim.const_mul ((ι) x)
  obtain ⟨n,hn⟩ := (lim'.eventually (Metric.closedBall_mem_nhds 0 zero_lt_one)).exists
  rw [dist_zero_right] at hn
  obtain ⟨y,hy⟩ := integral_approx v hn (pow_ne_zero (m+n) nz)
  let a := algebraMap (𝓞 F) F y
  refine ⟨a / b^n,sub ?_,?_⟩
  · rw [Metric.mem_ball,dist_eq_norm,← map_sub,div_sub' (pow_ne_zero n nz),mul_comm (b^n) x,
      map_div₀,norm_div,div_lt_iff₀ (norm_pos_iff.mpr ((map_ne_zero _).mpr (pow_ne_zero n nz)))]
    rw [pow_add,map_mul,norm_mul,map_pow (ι) b m] at hy
    exact hy.trans_le (mul_le_mul_of_nonneg_right hm.le (norm_nonneg _))
  intro w ne
  rw [div_eq_mul_inv,← inv_pow,map_mul,map_pow]
  exact (w.adicCompletionIntegers F).toSubring.mul_mem
    (coe_algebraMap_mem (𝓞 F) F w y) ((w.adicCompletionIntegers F).toSubring.pow_mem (away w ne) n)

end
end ACSP.Arithmetic.SplitApprox
