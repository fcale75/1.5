import ACSP.ProductIndex
import ACSP.FrameSignature

/-! # The Euler polynomial on a power of the elliptic curve

Use the product principal polarization on the source of the isogeny.
There is no need to descend this polarization or to assume a Künneth
formula for the Euler polynomial on the quotient.
-/
namespace ACSP.Inversion.Index
open NumberField Matrix Module Polynomial Hermitian Hermitian.QuaternionModel
noncomputable section
variable {F I J : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem det_form_ne (b : Basis I ℚ F) (d : Fˣ) : (form b d.val).det ≠ 0 := by
  have e := coordinates_unit b
  rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero] at e
  rw [form_eq,det_mul,det_mul,det_transpose,det_diagonal]
  exact mul_ne_zero (mul_ne_zero e (Finset.prod_ne_zero_iff.mpr
    (fun i _ => (d.isUnit.map (real b i)).ne_zero))) e

theorem det_blocks (T : J → Matrix I I ℝ) (t : ℝ) :
    (scalar (I × J) t + blockDiagonal T).det = ∏ j, (scalar I t + T j).det := by
  rw [← det_blockDiagonal (fun j => scalar I t + T j)]
  congr 1
  ext ⟨i,j⟩ ⟨u,v⟩
  by_cases h : j = v
  · subst v
    simp [blockDiagonal_apply,scalar_apply,diagonal_apply]
  · simp [blockDiagonal_apply,scalar_apply,h]

theorem block_roots (T : J → Matrix I I ℝ) (P : Polynomial ℝ)
    (rr : ∀ n : ℕ, (P.eval (n : ℝ))^2 =
      ((scalar (I × J) (n : ℝ) + blockDiagonal T).det)^2) :
    positiveRoots P = ∑ j, positiveRoots (-(T j)).charpoly := by
  have r (n : ℕ) : ((1 : ℝ) * P.eval (n : ℝ))^2 =
      ((scalar (I × J) (n : ℝ) + blockDiagonal T).det)^2 := by rw [one_mul,rr]
  have eq : (-(blockDiagonal T)).charpoly = ∏ j, (-(T j)).charpoly := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
    rintro _ ⟨n,rfl⟩
    simp only [Set.mem_ofPred_eq,eval_prod,Matrix.eval_charpoly,sub_neg_eq_add,det_blocks]
  rw [← product (fun j => (-(T j)).charpoly)
    (fun j => (Matrix.charpoly_monic _).ne_zero) Finset.univ,← eq]
  unfold positiveRoots
  rw [euler_roots P _ one_ne_zero r]

theorem block_index (b : Basis I ℚ F) (d : J → Fˣ) (j₀ : J) (σ : F →+* ℝ)
    (neg : σ (d j₀).val < 0) (pos : ∀ τ : F →+* ℝ, τ ≠ σ → 0 < τ (d j₀).val)
    (other : ∀ j, j ≠ j₀ → ∀ τ : F →+* ℝ, 0 < τ (d j).val)
    (r : J → ℝ) (hr : ∀ j, 0 < r j) (P : Polynomial ℝ)
    (rr : ∀ n : ℕ, (P.eval (n : ℝ))^2 =
      ((scalar (I × J) (n : ℝ) + blockDiagonal (fun j => r j • form b (d j).val)).det)^2) :
    P.eval 0 ≠ 0 ∧ positiveRoots P = 1 := by
  let T (j : J) := r j • form b (d j).val
  constructor
  · have h := rr 0
    rw [Nat.cast_zero,map_zero,zero_add,det_blockDiagonal] at h
    intro z
    rw [z,zero_pow (by decide)] at h
    apply pow_ne_zero 2 _ h.symm
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ (hr j).ne') (det_form_ne b _)
  have value (j : J) (n : ℕ) : ((1 : ℝ) * (-T j).charpoly.eval (n : ℝ))^2 =
      ((scalar I (n : ℝ) + r j • form b (d j).val).det)^2 := by
    rw [one_mul,Matrix.eval_charpoly,sub_neg_eq_add]
  rw [block_roots T P rr,Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ _)]
  · exact one b neg pos _ (hr j₀) one_ne_zero (value j₀)
  · intro j _ hj
    exact zero b (other j hj) _ (hr j) one_ne_zero (value j)

variable {D V : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    [AddCommGroup V] [Module D V] {H : Form D V} {σ : F →+* ℝ} {e : V} {a : F}
    {m : ℕ}

abbrev Complement (i : Fin 3 ⊕ Fin m) := {j : Fin 3 ⊕ Fin m // j ≠ i}

def complementaryForm (sig : Signature H σ e a) (b : Basis I ℚ F)
    (i : Fin 3 ⊕ Fin m) (r : Complement i → ℝ) :=
  blockDiagonal (fun j : Complement i => r j • form b (sig.diagonal m j.val).val)

theorem complement_index (sig : Signature H σ e a) (b : Basis I ℚ F)
    (i : Fin 3 ⊕ Fin m) (hi : i ≠ .inl 0)
    (r : Complement i → ℝ) (hr : ∀ j, 0 < r j) (P : Polynomial ℝ)
    (rr : ∀ n : ℕ, (P.eval (n : ℝ))^2 =
      ((scalar (I × Complement i) (n : ℝ) + complementaryForm sig b i r).det)^2) :
    P.eval 0 ≠ 0 ∧ positiveRoots P = 1 := by
  let j₀ : Complement i := ⟨.inl 0,Ne.symm hi⟩
  refine block_index b (fun j : Complement i => sig.diagonal m j.val) j₀ σ
    sig.2.1 sig.other ?_ r hr P rr
  intro j hj τ
  have h : j.val ≠ .inl 0 := fun e => hj (Subtype.ext e)
  rw [Signature.diagonal,positive_entries _ _ _ h,Units.val_one,map_one]
  exact one_pos

end
end ACSP.Inversion.Index
