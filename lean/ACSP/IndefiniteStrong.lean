import ACSP.PellAdeles
import ACSP.RationalHyperbolic

/-!
# Strong approximation for an indefinite quaternionic Hermitian form

Use two coefficients with opposite signs at one real place. If their
negative ratio is a square we have a rational isotropic vector. Otherwise
a unit of relative norm one in the associated quadratic field supplies
the small rational isometries.
-/
namespace ACSP.Arithmetic.FiniteIsometries
open Hermitian Hermitian.QuaternionModel NumberField Module
noncomputable section
variable {F D I : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] (B : QuaternionModel F D) {d : I → Fˣ}

theorem square_ratio {i j : I} (ne : i ≠ j) {z : F}
    (scale : z^2 = -(d i).val / (d j).val) :
    ∃ x, (B.hermitian d).h x x = 0 ∧ x ≠ 0 := by
  let b := Pi.basisFun D I
  let H := B.hermitian d
  let w := algebraMap F D z
  have diag (k : I) : H.h (b k) (b k) = algebraMap F D (d k).val := by
    rw [pair_axis]
    simp [b,Pi.basisFun_apply]
  have cross : H.h (b i) (w • b j) = 0 := by
    rw [H.mul_right,pair_axis]
    simp [b,Pi.basisFun_apply,ne.symm]
  refine ⟨b i + w • b j,?_,fun h => ?_⟩
  · change H.h _ _ = 0
    rw [H.add,H.add_right,H.add_right,cross,H.symm (b i) (w • b j),cross,star_zero,
      zero_add,add_zero,H.mul,H.mul_right,diag,diag]
    unfold w
    rw [B.star_scalar,← map_mul,← map_mul,← map_add,
      show (d i).val + z*((d j).val*z) = 0 by
        rw [← mul_assoc,mul_comm z (d j).val,mul_assoc,← pow_two,scale,
          mul_div_cancel₀ _ (d j).ne_zero,add_neg_cancel],map_zero]
  have bad := congrFun h i
  simp [b,Pi.basisFun_apply,ne] at bad

variable {B} [NumberField F] [CharZero D]

theorem strong_indefinite (norm : B.NormTheorem)
    {σ : F →+* ℝ} {i j : I} (neg : σ (d i).val < 0) (pos : 0 < σ (d j).val) :
    StrongApproximation (diagonal B d) ⊤ (fun _ => ⊤) := by
  have ne : i ≠ j := by rintro rfl; exact lt_asymm neg pos
  let r := -(d i).val / (d j).val
  have sign : 0 < σ r := by
    unfold r
    rw [map_div₀,map_neg]
    exact div_pos (neg_pos.mpr neg) pos
  by_cases square : ∃ z : F, z^2 = r
  · obtain ⟨z,hz⟩ := square
    exact strong_of_isotropic (square_ratio B ne hz)
  have : Fact (∀ z : F, z^2 ≠ r + 0*z) := ⟨fun z h => square ⟨z,by simpa using h⟩⟩
  have scale : (d i).val = -r * (d j).val := by
    unfold r
    rw [← neg_div,neg_neg,div_mul_cancel₀ _ (d j).ne_zero]
  obtain ⟨u,one,int,off⟩ := Pell.solution σ sign
  exact strong_of_moving norm ne (Pell.moving int B one off scale ne)

end
end ACSP.Arithmetic.FiniteIsometries
