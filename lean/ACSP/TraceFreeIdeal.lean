import ACSP.PELGroup

/-! # The traceless matrices have no proper nonzero additive Lie ideals -/
namespace ACSP.Picard.Sim.Infinitesimal
open Matrix Shear
open scoped Matrix
noncomputable section
variable {K : Type} [Field K] [CharZero K]
local notation "M" => Matrix (Fin 3) (Fin 3) K
variable {S : AddSubgroup (Matrix (Fin 3) (Fin 3) K)}

def Stable (S : AddSubgroup (M)) : Prop :=
  ∀ X : M, ∀ A ∈ S, X * A - A * X ∈ S

theorem from_entry (st : Stable S) {A : M} (mem : A ∈ S) {i j : Fin 3}
    (ne : i ≠ j) (nz : A j i ≠ 0) (a : K) : single i j a ∈ S := by
  let t := a / (2 * A j i)
  have h := st (single i j t) _ (st (single i j 1) _ mem)
  rw [mul_sub,sub_mul,← mul_assoc,single_mul_single_of_ne _ _ _ _ ne.symm,zero_mul,
    mul_assoc A,single_mul_single_of_ne _ _ _ _ ne.symm,mul_zero,← mul_assoc,
    single_mul_mul_single,single_mul_mul_single,zero_sub,sub_zero] at h
  have e := S.neg_mem h
  rw [neg_sub,sub_neg_eq_add,← single_add] at e
  have eq : 1 * A j i * t + t * A j i * 1 = a := by
    unfold t
    field_simp
    ring
  rwa [eq] at e

theorem reverse_entry (st : Stable S) {i j : Fin 3} (ne : i ≠ j)
    (mem : single i j (1:K) ∈ S) (a : K) : single j i a ∈ S :=
  from_entry st mem ne.symm (by simp) a

omit [CharZero K] in
theorem move_entry (st : Stable S) {i j : Fin 3} (mem : single i j (1:K) ∈ S)
    {k : Fin 3} (ne : k ≠ j) (a : K) : single k j a ∈ S := by
  have h := st (single k i a) _ mem
  rwa [single_mul_single_same,single_mul_single_of_ne _ _ _ _ ne.symm,mul_one,sub_zero] at h

theorem all_entries (st : Stable S) {i j : Fin 3} (mem : single i j (1:K) ∈ S)
    {k l : Fin 3} (kl : k ≠ l) (a : K) : single k l a ∈ S := by
  by_cases e : l = j
  · subst l
    exact move_entry st mem kl a
  exact move_entry st (reverse_entry st e (move_entry st mem e 1) 1) kl a

omit [CharZero K] in
theorem span_trace_free (st : Stable S)
    (all : ∀ i j : Fin 3, i ≠ j → ∀ a : K, single i j a ∈ S)
    (A : M) (tr : A.trace = 0) : A ∈ S := by
  have eq : A = ∑ i, ∑ j, (single i j (A i j) - single 0 0 (if j = i then A i i else 0)) := by
    have e (a : K) : single (0:Fin 3) (0:Fin 3) a = a • single 0 0 (1:K) := by
      rw [smul_single,smul_eq_mul,mul_one]
    simp only [Finset.sum_sub_distrib,← matrix_eq_sum_single]
    conv_rhs =>
      rhs
      arg 2
      ext i
      arg 2
      ext j
      rw [e]
    simp only [← Finset.sum_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    change A = A - A.trace • single 0 0 (1:K)
    rw [tr,zero_smul,sub_zero]
  rw [eq]
  refine S.sum_mem fun i _ => S.sum_mem fun j _ => ?_
  by_cases h : j = i
  · subst j
    simp only [↓reduceIte]
    by_cases e : i = 0
    · rw [e,sub_self]
      exact S.zero_mem
    have u := st (single i 0 (A i i)) _ (all 0 i (Ne.symm e) 1)
    rwa [single_mul_single_same,single_mul_single_same,mul_one,one_mul] at u
  simpa [h] using all i j (Ne.symm h) (A i j)

theorem trace_free_ideal (st : Stable S) {A : M} (mem : A ∈ S) (tr : A.trace = 0)
    (nz : A ≠ 0) (B : M) (tb : B.trace = 0) : B ∈ S := by
  by_cases ex : ∃ X ∈ S, ∃ i j, i ≠ j ∧ X j i ≠ 0
  · obtain ⟨X,h,i,j,ne,u⟩ := ex
    exact span_trace_free st (fun _ _ => all_entries st (from_entry st h ne u 1)) B tb
  push Not at ex
  have d (i : Fin 3) : A i i = A 0 0 := by
    by_cases e : i = 0
    · subst i
      rfl
    have h := ex _ (st (single 0 i 1) _ mem) i 0 e
    simpa [Matrix.mul_apply,Matrix.single_apply,sub_eq_zero] using h
  have z : A 0 0 = 0 := by
    have eq : (3:K) * A 0 0 = 0 := by
      simpa [Matrix.trace,Matrix.diag_apply,d] using tr
    exact (mul_eq_zero.mp eq).resolve_left (by norm_num)
  exfalso
  apply nz
  apply Matrix.ext
  intro i j
  by_cases e : j = i
  · subst j
    exact (d i).trans z
  exact ex A mem j i e

end
end ACSP.Picard.Sim.Infinitesimal
