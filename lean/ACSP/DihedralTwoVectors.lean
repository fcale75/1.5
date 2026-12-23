import ACSP.DihedralPairLengths

/-! # The two unit vectors, including equality of the projected lengths -/
namespace ACSP.Hermitian.Form
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module D V]
    (H : Form D V)
variable [Algebra ℚ D] (B : QuaternionModel ℚ D)
local notation "ι" => algebraMap ℚ D

theorem two_vectors (sur : B.NormTheorem) (L₀ L₁ : Submodule D V)
    {x y : V} {t u : ℚ} (hx : x ∈ L₀) (hy : y ∈ L₁) (ne : x ≠ y)
    (ht : 0 < t) (hu : t ≤ u) (xx : H.h x x = ι t) (yy : H.h y y = ι u)
    (orth : H.h (x-y) y = 0) :
    ∃ P : H.addedLine.UnitPair, P.first.1 ∈ L₀ ∧ P.first.2 = 0 ∧ P.second.1 ∈ L₁ := by
  rw [H.sub_left,sub_eq_zero,yy] at orth
  obtain ⟨b,hb,l,r,m,le⟩ := H.normalize_pair B sur ht hu xx yy orth
  let a := u/t
  have pos : 0 < a := lt_of_lt_of_le zero_lt_one le
  have small : 0 ≤ 1 - a⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ le)
  obtain ⟨c,hc⟩ := norm_nonnegative B sur small
  let z := (ι a⁻¹) • (b • y)
  have cross : H.h (b • x) z = 1 := by
    unfold z
    rw [H.mul_right,m,B.star_scalar,← map_mul]
    exact (congrArg (ι) (mul_inv_cancel₀ pos.ne')).trans (map_one _)
  have len : H.h z z = ι a⁻¹ := by
    unfold z
    rw [H.mul,H.mul_right,r,B.star_scalar,← map_mul (ι) (u/t)]
    change (ι) a⁻¹ * (ι) (a*a⁻¹) = _
    rw [mul_inv_cancel₀ pos.ne',map_one,mul_one]
  have diff : b • x ≠ z := by
    intro eq
    have h := len
    rw [← eq,l,← map_one (ι)] at h
    have e : 1 = a⁻¹ := (ι).injective h
    unfold z at eq
    rw [← e,map_one,one_smul] at eq
    exact ne (smul_right_injective V hb eq)
  refine ⟨⟨(b • x,0),(z,c),fun eq => diff (congrArg Prod.fst eq),?_,?_,?_⟩,
    L₀.smul_mem b hx,rfl,L₁.smul_mem _ (L₁.smul_mem _ hy)⟩
  · change H.h (b • x) (b • x) + (0 : D) * star 0 = 1
    rw [l,zero_mul,add_zero]
  · change H.h z z + c * star c = 1
    rw [len,hc,← map_add,add_sub_cancel,map_one]
  change H.h (b • x) z + 0 * star c = 1
  rw [cross,zero_mul,add_zero]

end
end ACSP.Hermitian.Form
