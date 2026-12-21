import ACSP.CurveFiberPoints
import ACSP.CurveResidues

/-! # Odd multiplication on the curve is onto with kernel of order m² -/
namespace ACSP.Inversion.HamiltonCurve
open WeierstrassCurve Polynomial
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2]

open Abscissa

variable [IsAlgClosed k] {m : ℕ}

theorem affine_count (odd : Odd m) {a b : k} (h : (E k).toAffine.Nonsingular a b) :
    Nat.card {P : Points k // m • P = Affine.Point.some a b h} = m^2 := by
  let A := Multiple.of_pos k m odd.pos
  exact (Nat.card_congr (A.points h)).trans (A.fiber_roots a odd)

theorem divide_odd (odd : Odd m) : Function.Surjective (fun P : Points k => m • P) := by
  intro Q
  cases Q with
  | zero => exact ⟨0,smul_zero _⟩
  | some a b h =>
    have pos : 0 < Nat.card {P : Points k // m • P = Affine.Point.some a b h} := by
      rw [affine_count odd h]
      exact pow_pos odd.pos _
    obtain ⟨P,hp⟩ := (Nat.card_pos_iff.mp pos).1
    exact ⟨P,hp⟩

omit [IsAlgClosed k] in
def translate_fiber (m : ℕ) (R : Points k) :
    {P : Points k // m • P = 0} ≃ {P : Points k // m • P = m • R} where
  toFun P := ⟨P.val+R,by rw [smul_add,P.property,zero_add]⟩
  invFun P := ⟨P.val-R,by rw [smul_sub,P.property,sub_self]⟩
  left_inv P := Subtype.ext (add_sub_cancel_right P.val R)
  right_inv P := Subtype.ext (sub_add_cancel P.val R)

theorem torsion_card (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] (odd : Odd m) :
    Nat.card {P : Points k // m • P = 0} = m^2 := by
  obtain ⟨b,h⟩ := all_x (0 : k)
  obtain ⟨R,e⟩ := divide_odd odd (Affine.Point.some 0 b h)
  change m • R = _ at e
  rw [Nat.card_congr (translate_fiber m R),e,affine_count odd h]

theorem torsion_bound (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] :
    ACSP.Arithmetic.HamiltonSplit.TorsionBound k where
  finite j := (Nat.card_pos_iff.mp (show 0 < Nat.card {P : Points k // j.n • P = 0} by
    rw [torsion_card k j.odd]; exact pow_pos j.odd.pos _)).2
  upper j := (torsion_card k j.odd).le

end
end ACSP.Inversion.HamiltonCurve
