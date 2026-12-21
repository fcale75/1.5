import ACSP.ClassicalForms
import ACSP.HeckeSubspace

/-! # The principal translations have finite order -/
namespace ACSP.Balls
open ClassSet Module Polynomial Matrix OddDivision
noncomputable section
variable {A T k K J : Type} [Group A] [Group T] [TopologicalSpace T]
    [Field k] [Field K] {Δ : Subgroup T} {e : T →* A} {Γ U : Subgroup A}
    {v : J → OddPlace T k Δ} {m : J → ℕ}


namespace Layer
variable {w : OddPlace T k Δ} {b : ℕ} (D : Layer e U w b)

theorem trivial (f : Classes Γ U → K) : D.act 0 f = f := by
  simpa only [zero_smul] using D.scalar 0 f

theorem power (X : Matrix (Fin 2) (Fin 2) w.F) (r : ℕ) :
    (D.act (Γ := Γ) (K := K) X) ^ r = D.act (r • X) := by
  induction r with
  | zero =>
    rw [pow_zero,zero_smul]
    exact LinearMap.ext fun f => (D.trivial f).symm
  | succ r ih =>
    rw [pow_succ,ih,succ_nsmul]
    exact LinearMap.ext fun f => (D.sum _ _ f).symm

theorem finite_order (X : Matrix (Fin 2) (Fin 2) w.F) :
    IsOfFinOrder (D.act (Γ := Γ) (K := K) X) := by
  classical
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨addOrderOf X,addOrderOf_pos X,?_⟩
  rw [D.power,addOrderOf_nsmul_eq_zero]
  exact LinearMap.ext D.trivial

end Layer

theorem semisimple_of_order [CharZero K] {I : Type} (T : End K (I → K))
    (h : IsOfFinOrder T) : T.IsSemisimple := by
  obtain ⟨r,hr,eq⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  apply End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C (1 : K) (Nat.cast_ne_zero.mpr hr.ne') one_ne_zero).squarefree
  rw [map_sub,map_pow,aeval_X,map_one,map_one,eq,sub_self]

theorem integral_eigenvalue {L I : Type} [NormedField L] [IsUltrametricDist L]
    {T : End L (I → L)} (h : IsOfFinOrder T) {f : I → L} (nz : f ≠ 0)
    {a : L} (ev : T f = a • f) : a ∈ order L := by
  obtain ⟨r,hr,eq⟩ := h.exists_pow_eq_one
  have v : T.HasEigenvector a f := ⟨End.mem_eigenspace_iff.mpr ev,nz⟩
  have e := v.pow_apply r
  rw [eq,End.one_apply] at e
  have pow : a ^ r = 1 := smul_left_injective L nz (e.symm.trans (one_smul L f).symm)
  change ‖a‖ ≤ 1
  by_contra! big
  have lt := one_lt_pow₀ big hr.ne'
  rw [← norm_pow,pow,norm_one] at lt
  exact lt_irrefl _ lt

end
end ACSP.Balls

