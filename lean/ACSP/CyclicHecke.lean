import Mathlib.Analysis.Normed.Ring.Ultra
import ACSP.CyclicNeighbors

/-! # The integral operator which is 2 on invariants and T on differences

Write E for the average over the powers of a. We use T(1-E)+2E.
On invariants the eigenvalue is the trace of the trivial representation
of dimension two. The term 2E disappears on reduction.
-/
namespace ACSP.ClassSet
open DoubleCoset OddDivision
noncomputable section
variable {A k R K : Type*} [Group A] [Field k] [CharP k 2] [CommRing R]
    {Γ U : Subgroup A} {S : Finset A} {a : A} {n : ℕ}

theorem inverse_odd {K : Type} [NormedField K] [IsUltrametricDist K]
    (decay : ‖(2:K)‖ < 1) (odd : Odd n) :
    ∃ b : order K, b * (n : order K) = 1 := by
  have one : ‖(n : K)‖ = 1 := by
    apply small_unit
    obtain ⟨m,rfl⟩ := odd
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,add_sub_cancel_right,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans_lt decay
  refine ⟨⟨(n : K)⁻¹,by change ‖(n:K)⁻¹‖ ≤ 1; rw [norm_inv,one,inv_one]⟩,Subtype.ext ?_⟩
  rw [Subring.coe_mul,Subring.coe_natCast,Subring.coe_one]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mp (one.symm ▸ one_ne_zero))

def adjusted (Γ U : Subgroup A) (a : A) (n : ℕ) (b : R) (S : Finset A) :
    Module.End R (Classes Γ U → R) :=
  b • ((hecke R Γ U S).comp (moving R Γ U a n)) +
    (2:R) • (LinearMap.id - b • moving R Γ U a n)

theorem adjusted_reduce (σ : R →+* k) (ha : a ∈ Subgroup.normalizer (U : Set A))
    (odd : Odd n) (hn : a^n ∈ U) {b : R} (ib : b * (n:R) = 1)
    (reps : Representatives U S) (Γ : Subgroup A) :
    ∃ T : Finset A, (∀ x ∈ T, ∃ d ∈ S, ∃ i : ℕ, d * a^i = x) ∧
      ∀ v, reduce σ Γ U (adjusted Γ U a n b S v) = neighbors k T (reduce σ Γ U v) := by
  obtain ⟨T,sub,eq⟩ := moving_neighbors σ ha odd hn reps Γ
  have val := congrArg σ ib
  rw [map_mul,map_natCast,odd_cast_two k odd,mul_one,map_one] at val
  refine ⟨T,sub,fun v => ?_⟩
  rw [adjusted,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    LinearMap.comp_apply,map_add,map_smulₛₗ,map_smulₛₗ,map_ofNat,CharTwo.two_eq_zero,
    zero_smul,add_zero,val,one_smul,eq]

theorem adjusted_coefficients {K : Type*} [CommRing K] (ι : R →+* K)
    (v : Classes Γ U → R) (a : A) (n : ℕ) (b : R) (S : Finset A) :
    coefficients ι (adjusted Γ U a n b S v) =
      adjusted Γ U a n (ι b) S (coefficients ι v) := by
  have powers (m : ℕ) : coefficients ι ((translate R Γ U a ^ m) v) =
      (translate K Γ U a ^ m) (coefficients ι v) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ',pow_succ' _ m,Module.End.mul_apply,
        Module.End.mul_apply,coefficients_translate,ih]
  have move : coefficients ι (moving R Γ U a n v) = moving K Γ U a n (coefficients ι v) := by
    simp only [moving,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
      LinearMap.sum_apply,map_sub,map_sum,map_smulₛₗ,map_natCast,powers]
  simp only [adjusted,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    LinearMap.sub_apply,LinearMap.id_apply,map_add,map_smulₛₗ,map_sub,map_ofNat,coefficients_hecke,move]

theorem adjusted_commute (reps : Representatives U S)
    (ha : a ∈ Subgroup.normalizer (U : Set A)) (away : ∀ d ∈ S, d*a = a*d)
    (v : Classes Γ U → R) (n : ℕ) (b : R) :
    adjusted Γ U a n b S (translate R Γ U a v) =
      translate R Γ U a (adjusted Γ U a n b S v) := by
  let T := translate R Γ U a
  have powers (m : ℕ) : (T ^ m) (T v) = T ((T ^ m) v) :=
    DFunLike.congr_fun (show T^m*T = T*T^m by rw [← pow_succ,← pow_succ']) v
  have move : moving R Γ U a n (T v) = T (moving R Γ U a n v) := by
    simp only [moving,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
      LinearMap.sum_apply,map_sub,map_sum,map_smul,show translate R Γ U a = T from rfl,powers]
  change moving R Γ U a n (translate R Γ U a v) = translate R Γ U a (moving R Γ U a n v) at move
  simp only [adjusted,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    LinearMap.sub_apply,LinearMap.id_apply,map_add,map_sub,map_smul,move,commute_class reps ha away]

theorem adjusted_fixed {v : Classes Γ U → R} (fix : translate R Γ U a v = v)
    (n : ℕ) (b : R) (S : Finset A) : adjusted Γ U a n b S v = (2:R) • v := by
  have powers (m : ℕ) : (translate R Γ U a ^ m) v = v := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ',Module.End.mul_apply,ih,fix]
  have move : moving R Γ U a n v = 0 := by
    simp only [moving,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
      LinearMap.sum_apply,powers,Finset.sum_const,Finset.card_range,Nat.cast_smul_eq_nsmul,sub_self]
  simp [adjusted,move]

theorem adjusted_difference (reps : Representatives U S)
    (ha : a ∈ Subgroup.normalizer (U : Set A)) (away : ∀ d ∈ S, d*a = a*d)
    (hn : a^n ∈ U) {b : R} (ib : b * (n:R) = 1) {v : Classes Γ U → R} {c : R}
    (ev : hecke R Γ U S v = c • v) :
    adjusted Γ U a n b S (translate R Γ U a v - v) = c • (translate R Γ U a v - v) := by
  let T := translate R Γ U a
  have powers (m : ℕ) : (T ^ m) (T v - v) = (T ^ (m+1)) v - (T ^ m) v := by
    rw [map_sub,pow_succ,Module.End.mul_apply]
  have tel : ∑ i ∈ Finset.range n, (T ^ i) (T v - v) = 0 := by
    simp only [powers,Finset.sum_range_sub (fun m => (T^m) v),pow_zero,Module.End.one_apply]
    exact sub_eq_zero.mpr (translate_period ha hn v)
  have move : b • moving R Γ U a n (T v - v) = T v - v := by
    rw [moving,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,LinearMap.sum_apply,
      tel,sub_zero,smul_smul,ib,one_smul]
  change b • moving R Γ U a n (translate R Γ U a v - v) = translate R Γ U a v - v at move
  rw [adjusted,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.smul_apply,
    ← map_smul,move,sub_self,smul_zero,add_zero,map_sub,commute_class reps ha away,ev,
    map_smul,smul_sub]

end
end ACSP.ClassSet
