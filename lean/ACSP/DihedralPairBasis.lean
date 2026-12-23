import ACSP.DihedralPerpendicularPair

/-! # Complete an orthogonal pair without moving either vector -/
namespace ACSP.Hermitian.Trace
open Module QuaternionModel
noncomputable section
variable {F D V : Type} [Field F] [CharZero F] [DivisionRing D] [StarRing D] [Algebra F D]
    [AddCommGroup V] [Module D V] [FiniteDimensional D V] {B : QuaternionModel F D}
    {H : Form D V} {σ : F →+* ℝ} {x y : V} {a : F} (sig : Signature H σ x a)
    (norm : B.NormTheorem)

include sig norm in
theorem extend_pair (n : ℕ) (dim : n+2 ≤ finrank D V) (y : V) :
    ∃ b : Fin n → V, (∀ i, H.h (b i) x = 0) ∧ (∀ i, H.h (b i) y = 0) ∧
      (∀ i, H.h (b i) (b i) = 1) ∧ ∀ i j, i ≠ j → H.h (b i) (b j) = 0 := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,
      fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨b,bx,by',diag,off⟩ := ih (by omega)
    obtain ⟨z,nz,zx,h⟩ := H.extra_vector x (Fin.cons y b : Fin (n+1) → V) (by omega)
    obtain ⟨t,ht⟩ := sig.rescale B norm z nz zx
    have zy : H.h z y = 0 := by simpa only [Fin.cons_zero] using h 0
    have zb (i : Fin n) : H.h z (b i) = 0 := by simpa only [Fin.cons_succ] using h i.succ
    refine ⟨Fin.cons (t • z) b,?_,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases
      · rw [Fin.cons_zero,H.mul,zx,mul_zero]
      · rw [Fin.cons_succ,bx]
    · intro i
      cases i using Fin.cases
      · rw [Fin.cons_zero,H.mul,zy,mul_zero]
      · rw [Fin.cons_succ,by']
    · intro i
      cases i using Fin.cases
      · rw [Fin.cons_zero,H.mul_right,H.mul,ht]
      · rw [Fin.cons_succ,diag]
    intro i j ne
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact False.elim (ne rfl)
    · rw [Fin.cons_zero,Fin.cons_succ,H.mul,zb,mul_zero]
    · rw [Fin.cons_zero,Fin.cons_succ,H.symm,H.mul,zb,mul_zero,star_zero]
    · rw [Fin.cons_succ,Fin.cons_succ]
      exact off _ _ (fun e => ne (congrArg Fin.succ e))

def binaryIndices (m : ℕ) : Fin 2 ⊕ Fin (m+1) ≃ Fin 3 ⊕ Fin m :=
  finSumFinEquiv.trans ((finCongr (by omega)).trans finSumFinEquiv.symm)

theorem binary_zero (m : ℕ) : binaryIndices m (.inl 0) = .inl 0 := by
  apply finSumFinEquiv.injective
  simp only [binaryIndices,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact Fin.ext rfl

theorem binary_one (m : ℕ) : binaryIndices m (.inl 1) = .inl 1 := by
  apply finSumFinEquiv.injective
  simp only [binaryIndices,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact Fin.ext rfl

theorem pair_basis (yx : H.h y x = 0) (yy : H.h y y = 1) (norm : B.NormTheorem)
    {m : ℕ} (dim : 3 + m = finrank D V) :
    let d := sig.diagonal m ∘ binaryIndices m
    ∃ f : ((Fin 2 ⊕ Fin (m+1)) → D) ≃ₗ[D] V,
      f (Pi.basisFun D _ (.inl 0)) = x ∧ f (Pi.basisFun D _ (.inl 1)) = y ∧
      ∀ z w, H.h (f z) (f w) = (B.hermitian d).h z w := by
  intro d
  obtain ⟨b,bx,by',diag,off⟩ := extend_pair sig norm (m+1) (by omega) y
  let v := Sum.elim ![x,y] b
  have gram (i) : H.h (v i) (v i) = algebraMap F D (d i).val := by
    by_cases e : i = .inl 0
    · subst i
      rw [show d (.inl 0) = Units.mk0 a sig.nonzero by
        dsimp only [d,Function.comp_apply]; rw [binary_zero]; rfl]
      exact sig.1
    have h : d i = 1 := positive_entries _ _ _ (by
      rw [← binary_zero]; exact (binaryIndices m).injective.ne e)
    rw [h,Units.val_one,map_one]
    cases i with
    | inl i =>
      fin_cases i
      · exact False.elim (e rfl)
      exact yy
    | inr i => exact diag i
  have perp (i j) (ne : i ≠ j) : H.h (v i) (v j) = 0 := by
    rcases i with i|i <;> rcases j with j|j
    · fin_cases i <;> fin_cases j
      · exact False.elim (ne rfl)
      · change H.h x y = 0
        rw [H.symm,yx,star_zero]
      · exact yx
      · exact False.elim (ne rfl)
    · rw [H.symm]
      fin_cases i
      · exact (congrArg star (bx j)).trans (star_zero D)
      · exact (congrArg star (by' j)).trans (star_zero D)
    · fin_cases j
      · exact bx i
      · exact by' i
    exact off _ _ (fun h => ne (congrArg Sum.inr h))
  obtain ⟨f,hf,eq⟩ := B.diagonal_basis (by simp; omega) gram perp
  exact ⟨f,hf _,hf _,eq⟩

end
end ACSP.Hermitian.Trace
