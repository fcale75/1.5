import ACSP.PerpendicularBasis

/-!
# Normalizing the positive coefficients of a quaternionic form

State the signatures on rational vectors. There is a negative vector
at the distinguished embedding and its perpendicular is positive
definite. At all other real embeddings the whole form is positive
definite. The norm theorem is used only on this perpendicular.
-/
namespace ACSP.Hermitian.QuaternionModel
open Module
noncomputable section

variable {F D V I : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    [AddCommGroup V] [Module D V] (B : QuaternionModel F D) (H : Form D V)

def Signature (σ : F →+* ℝ) (e : V) (a : F) : Prop :=
  H.h e e = algebraMap F D a ∧ σ a < 0 ∧
    (∀ x : V, x ≠ 0 → H.h x e = 0 → ∀ c : F, H.h x x = algebraMap F D c → 0 < σ c) ∧
    ∀ τ : F →+* ℝ, τ ≠ σ → ∀ x : V, x ≠ 0 → ∀ c : F, H.h x x = algebraMap F D c → 0 < τ c

variable {H} {σ : F →+* ℝ} {e : V} {a : F}

theorem Signature.nonzero (sig : Signature H σ e a) : a ≠ 0 := by
  intro eq
  have lt := sig.2.1
  rw [eq,map_zero] at lt
  exact lt_irrefl _ lt

theorem Signature.rescale [CharZero F] (sig : Signature H σ e a) (norm : B.NormTheorem)
    (x : V) (nx : x ≠ 0) (perp : H.h x e = 0) : Represented (H.h x x) := by
  obtain ⟨c,hc⟩ := B.fixed (H.symm x x).symm
  have pos (τ : F →+* ℝ) : 0 < τ c := by
    by_cases h : τ = σ
    · rw [h]
      exact sig.2.2.1 x nx perp c hc.symm
    exact sig.2.2.2 τ h x nx c hc.symm
  have ne : c ≠ 0 := by
    intro eq
    have h := pos σ
    rw [eq,map_zero] at h
    exact lt_irrefl _ h
  obtain ⟨u,hu⟩ := norm c⁻¹ (inv_ne_zero ne) (by
    intro τ
    rw [map_inv₀]
    exact inv_pos.mpr (pos τ))
  refine ⟨u,?_⟩
  rw [← hc,← Algebra.commutes c u,mul_assoc,← B.nrd_scalar,hu,← map_mul,mul_inv_cancel₀ ne,map_one]

variable [Fintype I] [DecidableEq I] {d : I → Fˣ} {b : I → V}

omit [DecidableEq I] in
theorem gram_diagonal (diag : ∀ i, H.h (b i) (b i) = algebraMap F D (d i).val)
    (off : ∀ i j, i ≠ j → H.h (b i) (b j) = 0) (x y : I → D) :
    H.h (Fintype.linearCombination D b x) (Fintype.linearCombination D b y) =
      (B.hermitian d).h x y := by
  rw [Fintype.linearCombination_apply,Fintype.linearCombination_apply,H.gram_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single j]
  · rw [diag]
  · intro i _ ne
    rw [off _ _ ne,mul_zero,zero_mul]
  · simp

variable [FiniteDimensional D V]
theorem diagonal_basis (dim : Fintype.card I = finrank D V)
    (diag : ∀ i, H.h (b i) (b i) = algebraMap F D (d i).val)
    (off : ∀ i j, i ≠ j → H.h (b i) (b j) = 0) :
    ∃ f : (I → D) ≃ₗ[D] V, (∀ i, f (Pi.basisFun D I i) = b i) ∧
      ∀ x y, H.h (f x) (f y) = (B.hermitian d).h x y := by
  let L := Fintype.linearCombination D b
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    funext i
    have h := B.gram_diagonal diag off x (Pi.basisFun D I i)
    change H.h (L x) _ = _ at h
    rw [hx,pair_axis] at h
    have z (y : V) : H.h 0 y = 0 := map_zero (H.pairing y)
    rw [z] at h
    exact (mul_eq_zero.mp h.symm).resolve_right ((d i).isUnit.map (algebraMap F D)).ne_zero
  refine ⟨LinearEquiv.ofInjectiveOfFinrankEq L inj (by rw [finrank_pi,dim]),?_,
    B.gram_diagonal diag off⟩
  intro i
  change Fintype.linearCombination D b _ = _
  simp [Fintype.linearCombination_apply,Pi.basisFun_apply,Pi.single_apply,ite_smul]

def oneNegative (a : Fˣ) (m : ℕ) (i : Fin 3 ⊕ Fin m) : Fˣ :=
  if i = Sum.inl 0 then a else 1

theorem positive_entries (a : Fˣ) (m : ℕ) (i : Fin 3 ⊕ Fin m) (h : i ≠ Sum.inl 0) :
    oneNegative a m i = 1 := ite_eq_right h

theorem Signature.normal_form [CharZero F] (sig : Signature H σ e a) (norm : B.NormTheorem)
    {m : ℕ} (dim : 3 + m = finrank D V) :
    ∃ f : ((Fin 3 ⊕ Fin m) → D) ≃ₗ[D] V, f (Pi.basisFun D _ (.inl 0)) = e ∧
      ∀ x y, H.h (f x) (f y) = (B.hermitian (oneNegative (Units.mk0 a sig.nonzero) m)).h x y := by
  let r : Fin 3 ⊕ Fin m ≃ Fin (m + 2 + 1) := finSumFinEquiv.trans (finCongr (by omega))
  have r0 : r (.inl 0) = 0 := Fin.ext rfl
  obtain ⟨b,hb,diag,off⟩ := Form.orthogonal_list (sig.rescale B norm) (m := m+2) (by omega)
  let d := oneNegative (Units.mk0 a sig.nonzero) m
  have gram (i : Fin 3 ⊕ Fin m) :
      H.h ((b ∘ r) i) ((b ∘ r) i) = algebraMap F D (d i).val := by
    by_cases h : i = .inl 0
    · subst i
      rw [Function.comp_apply,r0,hb]
      exact sig.1
    rw [Function.comp_apply,diag (r i) (by rw [← r0]; exact r.injective.ne h),
      show d i = 1 from positive_entries _ _ _ h,Units.val_one,map_one]
  obtain ⟨f,hf,eq⟩ := B.diagonal_basis (by simp [dim.symm]) gram
    (fun i j ne => off _ _ (r.injective.ne ne))
  exact ⟨f,by rw [hf,Function.comp_apply,r0,hb],eq⟩

end
end ACSP.Hermitian.QuaternionModel
