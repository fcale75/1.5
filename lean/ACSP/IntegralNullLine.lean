import ACSP.DiagonalSignature
import ACSP.RealUnitVectors

/-! # Orthogonal isotropic vectors at a single negative place -/
namespace ACSP.Arithmetic.IntegralRows
open Hermitian Hermitian.QuaternionModel Module RealIsometries
noncomputable section
section
variable {F D V : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    [AddCommGroup V] [Module D V] {H : Form D V}
    {τ : F →+* ℝ} {e : V} {a : F} (sig : Signature H τ e a)

include sig in
theorem isotropic_pair {x y : V} (xx : H.h x x = 0) (yy : H.h y y = 0)
    (ny : y ≠ 0) (xy : H.h x y = 0) : ∃ c : D, x = c • y := by
  have perp (v : V) (vv : H.h v v = 0) (ve : H.h v e = 0) : v = 0 := by
    by_contra nv
    have h := sig.2.2.1 v nv ve 0 (vv.trans (map_zero _).symm)
    rw [map_zero] at h
    exact lt_irrefl _ h
  have ne : H.h y e ≠ 0 := fun h => ny (perp y yy h)
  let c := H.h x e * (H.h y e)⁻¹
  refine ⟨c,sub_eq_zero.mp (perp _ ?_ ?_)⟩
  · have yx : H.h y x = 0 := by rw [H.symm x,xy,star_zero]
    rw [H.sub_left,H.sub_right,H.sub_right,H.mul_right,H.mul,H.mul_right,H.mul,
      xx,xy,yx,yy]
    simp
  rw [H.sub_left,H.mul,sub_eq_zero]
  exact (inv_mul_cancel_right₀ ne _).symm
end

variable {D I : Type} [NormedRing D] [StarRing D] [NormedAlgebra ℝ D]
    (B : QuaternionModel ℝ D) [Fintype I] (d : I → ℝˣ)

theorem norm_product (x y : D) : norm B (x*y) = norm B x * norm B y := by
  have : Nontrivial D := B.equiv.symm.injective.nontrivial
  apply (algebraMap ℝ D).injective
  rw [norm_scalar,map_mul,norm_scalar,star_mul,mul_assoc x y,← mul_assoc y,
    ← norm_scalar B y,Algebra.commutes (norm B y) (star x),← mul_assoc]

theorem null_axis (ha : B.a < 0) (hb : B.b < 0)
    (i : I) (pos : ∀ j, j ≠ i → 0 < (d j).val)
    (x : I → D) (nx : x ≠ 0) (iso : (B.hermitian d).h x x = 0) : x i ≠ 0 := by
  classical
  intro z
  have : Nontrivial D := B.equiv.symm.injective.nontrivial
  let w := fun j => if j = i then (1 : ℝ) else (d j).val
  have pw : ∀ j, 0 < w j := fun j => by
    unfold w
    split
    · exact zero_lt_one
    · exact pos j (by assumption)
  have h := length_pos B ha hb w pw x nx
  have eq : lengthSq B w x = lengthSq B (fun j => (d j).val) x := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases e : j = i
    · simp [e,z,RealIsometries.norm_zero]
    simp [w,e]
  apply h.ne'
  rw [eq]
  apply (algebraMap ℝ D).injective
  rw [diagonal_scalar,iso,map_zero]

end
end ACSP.Arithmetic.IntegralRows
