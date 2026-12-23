import ACSP.SnapperPaths
import ACSP.PicardCubeDifference

/-! # Pullback along f + n g varies quadratically in the Picard group -/
namespace ACSP.Polarization.Snapper
noncomputable section
variable {B : Type} [AddCommGroup B]
set_option maxHeartbeats 1600000

open Inversion CubeLaw
variable {M : Type} [CommGroup M] {c : M → B}

theorem along_powers (h : CubeLaw c) (x : M) (n : ℕ) :
    c (x^n) = (n.choose 2) • mixed c x x + n • c x := by
  induction n with
  | zero => simp [h.one]
  | succ n ih =>
    have e := h.power_left x x n
    rw [mixed,ih] at e
    rw [pow_succ,Nat.choose_succ_succ,Nat.choose_one_right,add_nsmul,succ_nsmul]
    rw [← e]
    abel

theorem pencil (h : CubeLaw c) (x y : M) (n : ℕ) :
    c (x^n*y) = n.choose 2 • mixed c x x + (n • (mixed c x y + c x) + c y) := by
  have e := h.power_left x y n
  rw [mixed,along_powers h] at e
  rw [nsmul_add,← e]
  abel

theorem cube_path (h : CubeLaw c) (x y : M) : path (fun n : ℕ => c (x^n*y)) := by
  simp_rw [pencil h x y]
  obtain ⟨p,hp⟩ := choose_polynomial 2
  exact ((constant_path (c y)).shift (mixed c x y + c x) id Polynomial.X
    (fun _ => Polynomial.eval_X)).shift (mixed c x x) (fun n => n.choose 2) p hp

end
end ACSP.Polarization.Snapper
