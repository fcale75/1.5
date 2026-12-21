import ACSP.WeilParabolic

/-!
# The two formulas in the Schrödinger model

Translate a value at x to zero before applying the parabolic
calculation. Conjugating the translation introduces the quadratic
phase for an upper shear and changes its argument for the Levi.
-/
namespace ACSP.Sp.Parameter
open Matrix Weil
open scoped Matrix
noncomputable section

variable {k I P : Type} [Field k] [Field P] [TopologicalSpace P] [IsTopologicalRing P]
    [Fintype I] [DecidableEq I] {ψ : Multiplicative P →* kˣ}
    {lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))}
    {ω : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P} {φ : Test k I P}

section
omit [TopologicalSpace P] [IsTopologicalRing P]

theorem levi_act (A : GL I P) (u y : I → P) :
    act (levi A) (Sum.elim u y) = Sum.elim (A.val *ᵥ u) (A.invᵀ *ᵥ y) := by
  change fromBlocks A.val 0 0 A.invᵀ *ᵥ Sum.elim u y = _
  simp [fromBlocks_mulVec]

theorem as_matrix (f : (I → P) ≃ₗ[P] (I → P)) :
    ∃ A : GL I P, ∀ x, A.valᵀ *ᵥ x = f x := by
  let B := LinearMap.toMatrix' f.toLinearMap
  have unit : IsUnit B := Matrix.mulVec_injective_iff_isUnit.mp (by
    intro a b e
    unfold B at e
    rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec] at e
    exact f.injective e)
  obtain ⟨A,ha⟩ := B.isUnit_transpose.mpr unit
  refine ⟨A,fun x => ?_⟩
  rw [ha,transpose_transpose]
  exact LinearMap.toMatrix'_mulVec _ _

end
variable [CharP k 2] [CharZero P]

theorem Covariant.levi_formula (cov : Covariant lc ω) (nt : ∃ t, ψ (.ofAdd t) ≠ 1)
    (one : φ.val 0 = 1) (even : ∀ x, φ.val (-x) = φ.val x)
    (A : GL I P) (f : Test k I P) (x : I → P) :
    (ω (levi A) f).val x = f.val (A.valᵀ *ᵥ x) := by
  have p : Preserves (levi A) := fun b => ⟨_,by rw [levi_act,mulVec_zero]⟩
  have e := cov.parabolic nt one even p (S lc (Sum.elim 0 (-(A.valᵀ *ᵥ x))) 0 f)
  rw [← LinearEquiv.mul_apply,cov,levi_act,mulVec_zero,mulVec_neg,mulVec_mulVec,
    ← transpose_mul,A.val_inv,transpose_one,one_mulVec,LinearEquiv.mul_apply] at e
  simpa [apply_pair] using e

theorem Covariant.shear_formula (cov : Covariant lc ω) (nt : ∃ t, ψ (.ofAdd t) ≠ 1)
    (one : φ.val 0 = 1) (even : ∀ x, φ.val (-x) = φ.val x)
    (B : Matrix I I P) (h : B.IsSymm) (f : Test k I P) (x : I → P) :
    (ω (upper B h) f).val x = (ψ (.ofAdd ((B *ᵥ x) ⬝ᵥ x / 2)) : k) * f.val x := by
  have p : Preserves (upper B h) := fun b => ⟨b,by rw [upper_act,mulVec_zero,add_zero]⟩
  have e := cov.parabolic nt one even p (S lc (Sum.elim 0 (-x)) 0 f)
  rw [← LinearEquiv.mul_apply,cov,upper_act,mulVec_neg,zero_add,LinearEquiv.mul_apply,
    apply_pair,apply_pair,zero_dotProduct,zero_add,zero_add,ofAdd_zero,map_one,Units.val_one,one_mul,
    smul_neg,zero_sub,neg_neg,zero_sub,neg_neg,neg_dotProduct,dotProduct_smul,
    smul_eq_mul,mul_comm (2:P)⁻¹,← div_eq_mul_inv,ofAdd_neg,map_inv] at e
  rw [← e,← mul_assoc,Units.mul_inv,one_mul]

end
end ACSP.Sp.Parameter
