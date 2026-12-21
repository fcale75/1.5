import ACSP.PrimeCounting
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # The Euler product bound for finite sums over ideals -/
namespace ACSP.Counting
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ideals" => Ideal (𝓞 F)


def weight (I : Ideals) : ℝ := (I.absNorm : ℝ)⁻¹

theorem weight_nonneg (I : Ideals) : 0 ≤ weight I := by unfold weight; positivity

theorem prime_weight (v : Pl) : weight v.asIdeal ≤ 1/2 := by
  have ne := mt (Ideal.absNorm_eq_zero_iff (I := v.asIdeal)).mp v.ne_bot
  have ne' := mt (Ideal.absNorm_eq_one_iff (I := v.asIdeal)).mp v.isPrime.ne_top
  have ge : (2 : ℝ) ≤ v.asIdeal.absNorm := by exact_mod_cast (show 2 ≤ v.asIdeal.absNorm by omega)
  rw [weight,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) ge

def supported (S : Finset Pl) (n : ℕ) : Finset Ideals :=
  (Ideal.finite_setOfPred_absNorm_le n).toFinset.filter fun I =>
    I ≠ ⊥ ∧ ∀ v : Pl, v.asIdeal ∣ I → v ∈ S

theorem supported_iff (S : Finset Pl) (n : ℕ) (I : Ideals) :
    I ∈ supported S n ↔ I.absNorm ≤ n ∧ I ≠ ⊥ ∧ ∀ v : Pl, v.asIdeal ∣ I → v ∈ S := by
  simp [supported]

theorem supported_empty (n : ℕ) : ∑ I ∈ supported (F := F) ∅ n, weight I ≤ 1 := by
  have sub : supported (F := F) ∅ n ⊆ {⊤} := by
    intro I h
    rw [supported_iff] at h
    apply Finset.mem_singleton.mpr
    by_contra ne
    obtain ⟨M,hm,le⟩ := Ideal.exists_le_maximal I ne
    have nz : M ≠ ⊥ := fun e => h.2.1 (eq_bot_iff.mpr (e ▸ le))
    have := h.2.2 ⟨M,hm.isPrime,nz⟩ (Ideal.dvd_iff_le.mpr le)
    simp at this
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub (fun I _ _ => weight_nonneg I)).trans ?_
  simp [weight]

theorem supported_factor (v : Pl) (S : Finset Pl) (n : ℕ) :
    ∑ I ∈ supported (insert v S) n, weight I ≤
      weight v.asIdeal * ∑ I ∈ supported (insert v S) n, weight I + ∑ I ∈ supported S n, weight I := by
  let T := supported (insert v S) n
  let f := fun I : Ideals => v.asIdeal * I
  have sub : T ⊆ T.image f ∪ supported S n := by
    intro I h
    rw [Finset.mem_union]
    obtain ⟨hi,ne,factors⟩ := (supported_iff _ _ _).mp h
    by_cases d : v.asIdeal ∣ I
    · obtain ⟨J,rfl⟩ := d
      refine Or.inl (Finset.mem_image.mpr ⟨J,(supported_iff _ _ _).mpr ⟨?_,?_,?_⟩,rfl⟩)
      · have pos : 0 < Ideal.absNorm (v.asIdeal * J) :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp ne)
        exact (Nat.le_of_dvd pos (by rw [map_mul]; exact dvd_mul_left _ _)).trans hi
      · rintro rfl
        exact ne (by simp)
      · exact fun w hw => factors w (dvd_mul_of_dvd_right hw _)
    · refine Or.inr ((supported_iff _ _ _).mpr ⟨hi,ne,fun w hw => ?_⟩)
      rcases Finset.mem_insert.mp (factors w hw) with rfl|h'
      · exact (d hw).elim
      · exact h'
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub (fun I _ _ => weight_nonneg I)).trans ?_
  refine (le_add_of_nonneg_right (Finset.sum_nonneg
    (s := T.image f ∩ supported S n) (fun I _ => weight_nonneg I))).trans ?_
  rw [Finset.sum_union_inter]
  have inj : Function.Injective f := mul_right_injective₀ (show v.asIdeal ≠ 0 from v.ne_bot)
  rw [Finset.sum_image inj.injOn,Finset.mul_sum]
  simp [weight,f,T,map_mul,mul_comm]

theorem supported_bound (S : Finset Pl) (n : ℕ) :
    ∑ I ∈ supported S n, weight I ≤ Real.exp (2 * ∑ v ∈ S, weight v.asIdeal) := by
  induction S using Finset.induction_on with
  | empty => simpa using supported_empty (F := F) n
  | @insert v S h ih =>
    let a := weight v.asIdeal
    let x := ∑ I ∈ supported (insert v S) n, weight I
    let y := ∑ I ∈ supported S n, weight I
    have b : x ≤ a*x + y := supported_factor v S n
    have hx : 0 ≤ x := Finset.sum_nonneg fun I _ => weight_nonneg I
    have ha : 0 ≤ a := weight_nonneg _
    have small : a ≤ 1/2 := prime_weight v
    have xy : x ≤ 2*y := by nlinarith
    have step : x ≤ (2*a+1)*y := by nlinarith
    rw [Finset.sum_insert h,mul_add,Real.exp_add]
    exact step.trans (mul_le_mul (Real.add_one_le_exp _) ih
      (Finset.sum_nonneg fun I _ => weight_nonneg I) (Real.exp_pos _).le)

theorem sum_ideals_of_primes (h : Summable fun v : Pl => weight v.asIdeal) :
    Summable (weight (F := F)) := by
  apply summable_of_sum_le (c := Real.exp (2 * ∑' v : Pl, weight v.asIdeal)) weight_nonneg
  intro T
  let n := T.sup Ideal.absNorm
  have sub : T ⊆ insert ⊥ (supported (bounded F n) n) := by
    intro I hi
    by_cases ne : I = ⊥
    · exact Finset.mem_insert.mpr (Or.inl ne)
    have le : Ideal.absNorm I ≤ n := Finset.le_sup (f := Ideal.absNorm) hi
    refine Finset.mem_insert.mpr (Or.inr ((supported_iff _ _ _).mpr ⟨le,ne,fun v hv => ?_⟩))
    apply (bounded_finite F n).mem_toFinset.mpr
    have pos : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp ne)
    exact (Nat.le_of_dvd pos (map_dvd Ideal.absNorm hv)).trans le
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub (fun I _ _ => weight_nonneg I)).trans ?_
  rw [Finset.sum_insert (by simp [supported_iff]),show weight (⊥ : Ideals) = 0 by simp [weight],
    zero_add]
  refine (supported_bound _ _).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  exact h.sum_le_tsum _ (fun _ _ => weight_nonneg _)

end
end ACSP.Counting
