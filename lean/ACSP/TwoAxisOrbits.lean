import ACSP.DiagonalSignature
import ACSP.NormalPlane
import ACSP.IsometryLocalNormal

/-! # Two rational orbits of nonisotropic lines

The sign at the distinguished embedding determines the line.
All other embeddings are positive, so matching the sign makes
the ratio of lengths a reduced norm.
-/
namespace ACSP.Hermitian.QuaternionModel
open Module
noncomputable section
variable {F D I : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] (B : QuaternionModel F D) (d : I → Fˣ)
    {σ : F →+* ℝ} {i j : I}
local notation "H" => B.hermitian d
local notation "e" => Pi.basisFun D I

def vectorFixer (i : I) : Subgroup (H).group :=
  (MulAction.stabilizer ((I → D) ≃ₗ[D] (I → D)) ((e) i)).comap (H).group.subtype

omit [DecidableEq I] in
theorem length_sum (x : I → D) :
    (H).h x x = algebraMap F D (∑ i, (d i).val * B.nrd (x i)) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,nrd_scalar,← mul_assoc,Algebra.commutes]

variable [CharZero D]

theorem line_to_axis (norm : B.NormTheorem) (x : I → D)
    {a : F} (nz : a ≠ 0) (eq : (H).h x x = algebraMap F D a)
    (i : I) (positive : ∀ ν : F →+* ℝ, 0 < ν ((d i).val / a)) :
    ∃ (g : (H).group) (b : D), b ≠ 0 ∧ g.val ((e) i) = b • x := by
  obtain ⟨b,hb⟩ := norm _ (div_ne_zero (d i).ne_zero nz) positive
  have he : (H).h ((e) i) ((e) i) = algebraMap F D (d i).val := by
    rw [pair_axis]
    simp [Pi.basisFun_apply]
  have hx : (H).h (b • x) (b • x) = algebraMap F D (d i).val := by
    rw [Form.mul,Form.mul_right,eq,← mul_assoc,← Algebra.commutes,mul_assoc,
      ← B.nrd_scalar,← map_mul,hb,mul_div_cancel₀ _ nz]
  obtain ⟨g,h,_⟩ := Reversal.carry B (d i).ne_zero he hx
  refine ⟨g,b,?_,h⟩
  intro z
  apply B.norm_axis_ne d i
  rw [he,← hx,z,zero_smul]
  simp [hermitian]

theorem two_axes (hd : B.definite) (norm : B.NormTheorem)
    (neg : σ (d i).val < 0) (pos : 0 < σ (d j).val)
    (other : ∀ ν : F →+* ℝ, ν ≠ σ → ∀ l, 0 < ν (d l).val)
    (x : I → D) (h : (H).h x x ≠ 0) :
    ∃ l, (l = i ∨ l = j) ∧ ∃ (g : (H).group) (b : D), b ≠ 0 ∧ g.val ((e) l) = b • x := by
  let a := ∑ l, (d l).val * B.nrd (x l)
  have eq : (H).h x x = algebraMap F D a := B.length_sum d x
  have nz : a ≠ 0 := fun z => h (by rw [eq,z,map_zero])
  have nx : x ≠ 0 := by intro z; exact h (by simp [z,hermitian])
  have good (ν : F →+* ℝ) (ne : ν ≠ σ) (l : I) : 0 < ν ((d l).val / a) := by
    rw [map_div₀]
    exact div_pos (other ν ne l) (positive_on_support hd x nx (fun m _ => other ν ne m) a eq)
  rcases lt_or_gt_of_ne ((map_ne_zero σ).mpr nz) with n|p
  · refine ⟨i,.inl rfl,B.line_to_axis d norm x nz eq i (fun ν => ?_)⟩
    by_cases beq : ν = σ
    · rw [beq,map_div₀]; exact div_pos_of_neg_of_neg neg n
    exact good ν beq i
  refine ⟨j,.inr rfl,B.line_to_axis d norm x nz eq j (fun ν => ?_)⟩
  by_cases beq : ν = σ
  · rw [beq,map_div₀]; exact div_pos pos p
  exact good ν beq j

end
end ACSP.Hermitian.QuaternionModel
