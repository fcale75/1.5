import ACSP.DepthShears

/-! # Periods of every principal invariant -/
namespace ACSP.Sp.Parameter.Depth
open Matrix Weil
open scoped Matrix
noncomputable section
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} {c s : Pˣ} {t : P}
variable [CharZero P] [ProperSpace P] {k : Type} [Field k] [CharP k 2]
    {ψ : P → kˣ} (A : Base O ψ) (i : I)
local notation "W" => Test k I P
local notation "ω" => A.action i c
variable {f : Test k I P}

local notation "w₀" => swap I (1:P)

theorem Fourier_support (fix : Fixed A i c t f) :
    UpperFixed A i c t (ω (w₀)⁻¹ f) := by
  intro j b hb
  let B := single j j (t * -b)
  have sym : B.IsSymm := transpose_single _ _ _
  have eq := swap_shear (I := I) (one_ne_zero (α := P)) B sym
  have a : ((1:P)⁻¹ * -(1:P)⁻¹) • B = single j j (t*b) := by
    ext l r
    simp [B,mul_neg,single_apply]
  have e : (w₀) * upper (single j j (t*b)) (transpose_single _ _ _) =
      lower B sym * (w₀) := by
    convert eq using 2
    exact Subtype.ext (by simp only [upper,a])
  apply (ω (w₀)).injective
  have cancel : ω (w₀) (ω (w₀)⁻¹ f) = f := by
    rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one]
    rfl
  rw [← LinearEquiv.mul_apply,← map_mul,e,map_mul,LinearEquiv.mul_apply,cancel]
  exact fix _ (lower_single j (O.neg_mem hb))

theorem periods (h : Bounds O c s t) (fix : Fixed A i c t f)
    {v : I → P} (a : Small O c s v) (x : I → P) : f.val (x-v) = f.val x := by
  let z := ω (w₀)⁻¹ f
  have wz : ω (w₀) z = f := by
    unfold z
    rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one]
    rfl
  have modulated : Shift A c v 0 z = z := by
    apply Subtype.ext
    funext y
    rw [shift_eval,smul_zero,sub_zero]
    by_cases b : z.val y = 0
    · rw [b,mul_zero]
    have l := support A i h (Fourier_support A i fix) y b
    rw [dotProduct_comm,phase A l a,Units.val_one,one_mul]
  have e : act (w₀) (Sum.elim v 0) = Sum.elim (0 : I → P) v := by
    simp [Sp.act,swap_matrix one_ne_zero,fromBlocks_mulVec]
  have q := A.covariance i c (w₀) (Sum.elim v 0) 0
  rw [e] at q
  have fixed : Shift A c 0 v f = f := by
    have b := DFunLike.congr_fun q z
    rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,wz] at b
    exact b.symm.trans ((congrArg (ω (w₀)) modulated).trans wz)
  rw [← translation A (c := c),fixed]

end
end ACSP.Sp.Parameter.Depth
