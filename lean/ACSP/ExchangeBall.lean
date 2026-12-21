import ACSP.DiagonalExchange

/-!
# The image of the integral ball under exchange

Covariance determines the support and constancy on that support.
Write a(s) for the value at zero. This scalar is nonzero.
-/
namespace ACSP.Sp.Gauss
open Matrix Parameter Weil
open scoped Matrix
noncomputable section
variable {P k : Type} [NontriviallyNormedField P] [Field k]
    {O : Subring P} {ψ : P → kˣ} {A : Base O ψ}
    {ω : G P →* Test k (Fin 2) P ≃ₗ[k] Test k (Fin 2) P} {φ : Test k (Fin 2) P}

def integral (O : Subring P) (s : Pˣ) (x : Plane P) := ∀ i, (D s *ᵥ x) i ∈ O

abbrev coeff (ω : G P →* Test k (Fin 2) P ≃ₗ[k] Test k (Fin 2) P)
    (φ : Test k (Fin 2) P) (s : Pˣ) := (ω (w s) φ).val 0

variable (H : Standard A ω) (ball : Ball O φ)
include H ball

theorem lattice_fixed (s : Pˣ) (a b : Plane P) (ha : ∀ i, a i ∈ O) (hb : ∀ i, b i ∈ O) :
    op (A.lc 1) (Sum.elim (-(D s *ᵥ b)) (D s⁻¹ *ᵥ a)) (ω (w s) φ) = ω (w s) φ := by
  have fixed := A.dual.fixed (A.lc 1) A.half ball (Sum.elim a b)
    (by rintro (i|i); exact ha i; exact hb i)
  have e := congrArg (ω (w s)) fixed
  unfold op at e ⊢
  rw [← LinearEquiv.mul_apply,H.cov,exchange,LinearEquiv.mul_apply] at e
  exact e

theorem on_ball (s : Pˣ) (x : Plane P) (hx : integral O s x) :
    (ω (w s) φ).val x = coeff ω φ s := by
  have e := lattice_fixed H ball s (D s *ᵥ x) 0 hx (fun _ => O.zero_mem)
  rw [mulVec_zero,neg_zero,mulVec_mulVec,dmul,inv_mul_cancel,done,one_mulVec] at e
  have p := congrArg (fun f : Test k (Fin 2) P => f.val x) e
  simpa [op,apply_pair,coeff] using p.symm

theorem off_ball (s : Pˣ) (x : Plane P) (hx : ¬integral O s x) :
    (ω (w s) φ).val x = 0 := by
  by_contra nz
  apply hx
  intro i
  apply A.dual.detect
  intro b hb
  let v : Plane P := Pi.single i b
  have hv (j) : (-v) j ∈ O := by
    apply O.neg_mem
    by_cases h : j = i
    · simpa [v,h] using hb
    simp [v,Pi.single_eq_of_ne h]
  have e := lattice_fixed H ball s 0 (-v) (fun _ => O.zero_mem) hv
  rw [mulVec_neg,neg_neg,mulVec_zero] at e
  have p := congrArg (fun f : Test k (Fin 2) P => f.val x) e
  have d : (D s *ᵥ v) ⬝ᵥ x = (D s *ᵥ x) i * b := by
    rw [← show vecMul v (D s) = D s *ᵥ v by rw [← mulVec_transpose,(sym s).eq],
      ← dotProduct_mulVec]
    unfold v
    rw [single_dotProduct,mul_comm]
  have q : (A.char 1 (.ofAdd ((D s *ᵥ x) i * b)) : k) * (ω (w s) φ).val x = (ω (w s) φ).val x := by
    simpa only [op,apply_pair,smul_zero,sub_zero,zero_add,d] using p
  exact Units.ext (mul_right_cancel₀ nz (q.trans (one_mul _).symm))

theorem coeff_ne (s : Pˣ) : coeff ω φ s ≠ 0 := by
  intro e
  have z : ω (w s) φ = 0 := by
    apply Subtype.ext
    funext x
    by_cases h : integral O s x
    · exact (on_ball H ball s x h).trans e
    exact off_ball H ball s x h
  exact zero_ne_one (((ω (w s)).map_eq_zero_iff.mp z) ▸ ball.one)

theorem scalar_one : ω (w 1) φ = coeff ω φ 1 • φ := by
  apply Subtype.ext
  funext x
  rw [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul]
  have e : integral O 1 x ↔ ∀ i, x i ∈ O := by rw [integral,done,one_mulVec]
  by_cases h : integral O 1 x
  · rw [on_ball H ball 1 x h,ball.1 _ (e.mp h),mul_one]
  rw [off_ball H ball 1 x h,ball.2 _ (mt e.mpr h),mul_zero]

end
end ACSP.Sp.Gauss
