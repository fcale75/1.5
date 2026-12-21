import ACSP.TransvectionCenter
import ACSP.IsotropicStrong
import ACSP.IsometryCSP

/-!
# Rational isotropy when there is only one real embedding

The negative of the ratio of two entries of opposite signs is
totally positive. A rational quaternion with that norm produces
a rational isotropic vector. In particular this works over ℚ.
-/
namespace ACSP.Arithmetic.FiniteIsometries
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain Module
noncomputable section
variable {F D I : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] {B : QuaternionModel F D} {d : I → Fˣ}

theorem opposite [Subsingleton (F →+* ℝ)] (norm : B.NormTheorem)
    {σ : F →+* ℝ} {i j : I} (neg : σ (d i).val < 0) (pos : 0 < σ (d j).val) :
    ∃ x, (B.hermitian d).h x x = 0 ∧ x ≠ 0 := by
  have ne : i ≠ j := by rintro rfl; exact lt_asymm neg pos
  obtain ⟨z,hz⟩ := norm (-(d i).val / (d j).val)
    (div_ne_zero (neg_ne_zero.mpr (d i).ne_zero) (d j).ne_zero) (fun τ => by
      rw [Subsingleton.elim τ σ,map_div₀,map_neg]
      exact div_pos (neg_pos.mpr neg) pos)
  let b := Pi.basisFun D I
  let H := B.hermitian d
  have diag (k : I) : H.h (b k) (b k) = algebraMap F D (d k).val := by
    rw [pair_axis]
    simp [b,Pi.basisFun_apply]
  have cross : H.h (b i) (z • b j) = 0 := by
    rw [H.mul_right,pair_axis]
    simp [b,Pi.basisFun_apply,ne.symm]
  refine ⟨b i + z • b j,?_,fun h => ?_⟩
  · change H.h _ _ = 0
    rw [H.add,H.add_right,H.add_right,cross,H.symm (b i) (z • b j),cross,star_zero,
      zero_add,add_zero,H.mul,H.mul_right,diag,diag,← mul_assoc,← Algebra.commutes,
      mul_assoc,← B.nrd_scalar,hz,← map_mul,mul_comm (d j).val,div_mul_cancel₀ _ (d j).ne_zero,
      map_neg,add_neg_cancel]
  have bad := congrFun h i
  simp [b,Pi.basisFun_apply,ne] at bad

variable [CharZero D] [NumberField F]

theorem strong_of_isotropic (iso : ∃ x, (B.hermitian d).h x x = 0 ∧ x ≠ 0) :
    StrongApproximation (diagonal B d) ⊤ (fun _ => ⊤) :=
  (factors B d).strong (standard B d) iso

theorem arithmetic_of_isotropic [Nontrivial I] (iso : ∃ x, (B.hermitian d).h x x = 0 ∧ x ≠ 0)
    (higher : ∀ v, HigherRankAt (diagonal B d) v) : PerfectAndInverted (diagonal B d) :=
  of_centrality (Isotropic.normal B d iso) (strong_of_isotropic iso).dense higher

end
end ACSP.Arithmetic.FiniteIsometries
