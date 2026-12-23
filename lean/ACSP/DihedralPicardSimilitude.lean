import ACSP.DihedralPicardDouble

/-! # Odd similitudes preserve the required tensor power -/
namespace ACSP.Hermitian.Form.UnitPair.Frame
open Matrix Inversion
noncomputable section
variable {D O C I : Type} [DivisionRing D] [StarRing D] [Ring O] [StarRing O]
    [AddCommGroup C] [Fintype I] [DecidableEq I] {ι : OrderEmbedding O D}
namespace PicardAction
variable (B : PicardAction ι I C) {L : C}

variable [CharZero D]

theorem double_zero (symm : B.inv L = L) (z : B.polar (L + L) = 0) :
    L + L = 0 := by
  have e : B.polar L = 0 := by
    ext i j
    have h := congrArg (fun M : Matrix I I D => M i j) z
    change B.polar (L + L) i j = 0 at h
    rw [map_add,Matrix.add_apply,← two_mul] at h
    exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  exact neg_eq_iff_add_eq_zero.mp ((B.negate L e).symm.trans symm)

theorem odd_pull (symm : B.inv L = L) (g : Matrix I I O)
    (level : ∃ X, g = 1 + X + X) {p : ℕ} (odd : Odd p)
    (scale : (ι.inc.mapMatrix g)ᴴ * B.polar L * ι.inc.mapMatrix g = p • B.polar L) :
    B.pull g L = p • L := by
  obtain ⟨X,rfl⟩ := level
  obtain ⟨n,rfl⟩ := odd
  let W := B.pull (1+X) L + B.pull X L - L - n • L
  have s : B.inv W = W := by
    unfold W
    rw [map_sub,map_sub,map_add,map_nsmul,B.comm,B.comm,symm]
  have d : W + W = B.pull (1+X+X) L - (2*n+1) • L := by
    rw [add_nsmul,one_nsmul,mul_smul,two_smul]
    unfold W
    calc
      _ = (B.pull (1+X) L + B.pull X L + (B.pull (1+X) L + B.pull X L))
          - L - (L + (n • L + n • L)) := by abel
      _ = _ := by rw [← B.double_pull symm]; abel
  apply sub_eq_zero.mp
  rw [← d]
  apply B.double_zero s
  rw [d,map_sub,B.adjoint,map_nsmul,scale,sub_self]

end PicardAction
end
end ACSP.Hermitian.Form.UnitPair.Frame
