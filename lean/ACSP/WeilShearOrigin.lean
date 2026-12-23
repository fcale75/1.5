import ACSP.WeilOriginScalar
import ACSP.SiegelDilation

/-! Conjugation by the Levi element with multiplier two takes U(C)
to U(4C). The two orders of applying this element and U(C) act
the same way on evaluation at zero, so U(3C) acts trivially. -/
namespace ACSP.Sp.Parameter
open Matrix Weil
open scoped Matrix
noncomputable section

variable {k I P : Type} [Field k] [Field P] [TopologicalSpace P] [IsTopologicalRing P]
    [Fintype I] [DecidableEq I] {ψ : Multiplicative P →* kˣ}
    {lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))}
    {ω : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P} {φ : Test k I P}


variable [CharZero P]

theorem Covariant.shear_origin (cov : Covariant lc ω) (nt : ∃ t, ψ (.ofAdd t) ≠ 1)
    (one : φ.val 0 = 1) (B : Matrix I I P) (h : B.IsSymm)
    (f : Test k I P) : (ω (upper B h) f).val 0 = f.val 0 := by
  let d := levi (twiceMatrix I P)
  let b : symmetricSpace I P := ⟨B,h⟩
  let c := (3:P)⁻¹ • b
  have tri : (4:ℕ) • c = b + c := by
    rw [show (4:ℕ) = 3 + 1 from rfl,add_smul,one_smul,← Nat.cast_smul_eq_nsmul P]
    norm_num
    exact smul_inv_smul₀ (by norm_num : (3:P) ≠ 0) b
  have m : d * upperShear c = upper B h * (upperShear c * d) := by
    have e := levi_upperShear (twiceMatrix I P) c
    rw [fourfold,tri,upperShear_add] at e
    rw [← mul_assoc]
    exact mul_inv_eq_iff_eq_mul.mp e
  have pd : Preserves d := fun a => ⟨_,by rw [levi_act,mulVec_zero]⟩
  have pc : Preserves (upperShear c) := fun a => ⟨a,by
    have hc : c.val.IsSymm := c.property
    exact (upper_act c.val hc a 0).trans (by rw [mulVec_zero,add_zero])⟩
  obtain ⟨x,rfl⟩ := (ω (upperShear c * d)).surjective f
  rw [← LinearEquiv.mul_apply,← map_mul,← m,map_mul,map_mul,LinearEquiv.mul_apply,
    LinearEquiv.mul_apply,cov.origin_scalar nt one pd (ω (upperShear c) x),
    cov.origin_scalar nt one pc x,cov.origin_scalar nt one pc (ω d x),
    cov.origin_scalar nt one pd x,mul_left_comm]

theorem Covariant.shear_any_char (cov : Covariant lc ω) (nt : ∃ t, ψ (.ofAdd t) ≠ 1)
    (one : φ.val 0 = 1)
    (B : Matrix I I P) (h : B.IsSymm) (f : Test k I P) (x : I → P) :
    (ω (upper B h) f).val x = (ψ (.ofAdd ((B *ᵥ x) ⬝ᵥ x / 2)) : k) * f.val x := by
  have e := cov.shear_origin nt one B h (S lc (Sum.elim 0 (-x)) 0 f)
  rw [← LinearEquiv.mul_apply,cov,upper_act,mulVec_neg,zero_add,LinearEquiv.mul_apply,
    apply_pair,apply_pair,zero_dotProduct,zero_add,zero_add,ofAdd_zero,map_one,Units.val_one,one_mul,
    smul_neg,zero_sub,neg_neg,zero_sub,neg_neg,neg_dotProduct,dotProduct_smul,
    smul_eq_mul,mul_comm (2:P)⁻¹,← div_eq_mul_inv,ofAdd_neg,map_inv] at e
  rw [← e,← mul_assoc,Units.mul_inv,one_mul]

end
end ACSP.Sp.Parameter

