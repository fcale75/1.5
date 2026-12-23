import ACSP.DihedralDisjointLines

/-! # Any negative vector can be used as the distinguished axis -/
namespace ACSP.Hermitian.Trace
open Module QuaternionModel Isotropic
noncomputable section
variable {F E V : Type} [Field F] [DivisionRing E] [StarRing E] [Algebra F E]
    [AddCommGroup V] [Module E V] (B : QuaternionModel F E)
    {H : Form E V} {σ : F →+* ℝ} {u : V} {a : F}
local notation "ι" => algebraMap F E

theorem change_axis (defi : B.definite) (sig : Signature H σ u a)
    {v : V} {b : F} (vv : H.h v v = ι b) (neg : σ b < 0) : Signature H σ v b := by
  have bn : b ≠ 0 := fun eq => (ne_of_lt neg) (by rw [eq,map_zero])
  have nv : v ≠ 0 := by
    intro e
    rw [e,zero_left] at vv
    exact bn ((ι).injective (vv.symm.trans (map_zero _).symm))
  have vu : H.h v u ≠ 0 := fun eq => neg.not_ge (sig.2.2.1 v nv eq b vv).le
  refine ⟨vv,neg,?_,sig.2.2.2⟩
  intro z nz zv c zz
  let q := -(H.h z u * (H.h v u)⁻¹)
  have perp : H.h (z + q • v) u = 0 := by
    unfold q
    rw [H.add,H.mul,neg_mul,mul_assoc,inv_mul_cancel₀ vu,mul_one,
      add_neg_cancel]
  have ne : z + q • v ≠ 0 := by
    intro e
    have eq := congrArg (fun x => H.h x v) e
    change H.h (z + q • v) v = H.h 0 v at eq
    rw [H.add,zv,zero_add,H.mul,vv,zero_left] at eq
    have h := (mul_eq_zero.mp eq).resolve_right ((map_ne_zero _).mpr bn)
    exact nz (by simpa [h] using e)
  have len : H.h (z + q • v) (z + q • v) = ι (c + b * B.nrd q) := by
    refine pythagoras ?_ zz ?_
    · rw [H.mul_right,zv,zero_mul]
    · rw [H.mul_right,H.mul,vv,← Algebra.commutes b q,mul_assoc,← B.nrd_scalar,map_mul]
  have pos := sig.2.2.1 _ ne perp _ len
  rw [map_add,map_mul] at pos
  exact lt_of_lt_of_le pos (add_le_of_nonpos_right
    (mul_nonpos_of_nonpos_of_nonneg neg.le (B.nrd_nonneg defi _ σ)))

end
end ACSP.Hermitian.Trace
