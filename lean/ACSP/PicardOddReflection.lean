import ACSP.PicardCubeDifference
import Mathlib.Algebra.Ring.Parity

/-! # Equality of opposite restrictions kills the mixed term at odd order -/
namespace ACSP.Inversion.CubeLaw
noncomputable section
variable {M A : Type} [CommGroup M] [AddCommGroup A] {c : M → A} (h : CubeLaw c)

include h in
theorem reflection {d b : M} (even : c (d*b) = c (d*b⁻¹))
    (van : c b = 0) (neg : c b⁻¹ = 0) {n : ℕ} (odd : Odd n) (tor : b^n = 1) :
    c (d*b) = c d := by
  have e : mixed c b d = mixed c b⁻¹ d := by
    rw [flip,flip (x := b⁻¹),mixed,mixed,even,van,neg]
  have two : mixed c b d + mixed c b d = 0 := by
    rw [show mixed c b d + mixed c b d = mixed c b d + mixed c b⁻¹ d from
      congrArg (fun t => mixed c b d + t) e,← h.add_left,mul_inv_cancel]
    simp [mixed,h.one]
  have z : n • mixed c b d = 0 := by
    rw [← h.power_left,tor]
    simp [mixed,h.one]
  obtain ⟨m,rfl⟩ := odd
  rw [add_nsmul,one_nsmul,mul_nsmul,two_nsmul,two,nsmul_zero,zero_add,
    flip,mixed,van,sub_zero,sub_eq_zero] at z
  exact z

end
end ACSP.Inversion.CubeLaw
