import ACSP.HurwitzTransformBox

/-! # The coefficient contributed by one grid point -/
namespace ACSP.Hurwitz.FiniteModel
open Formula Matrix
noncomputable section
variable {p : ℕ} (hp : p = 3 ∨ p = 5)
open Sp
variable [Fact p.Prime] {k : Type} [Field k] [CharP k 2] (D : Formulas (ZMod p) k)
    (a : k) (poly : a^degree p = 1+a)
    (psi : (D.ψ 1 : k) = a^(if p = 3 then 1 else 3))
    {t : k} (tw : t = a^(if p = 3 then 1 else 5))
    {w : Bool} {g : GroupSp (Fin 3) (ZMod p)} (mat : MatchesTransform w g)

def momentumEntry (s : k) (u v y : Space (ZMod p)) (out : Space (ZMod p) × Space (ZMod p)) :=
  if out.1 = y then s * (D.ψ (((out.2 ⬝ᵥ out.1) - (v ⬝ᵥ u))/2) : k) else 0

include hp poly psi tw mat in
theorem packed_term (j l : ℕ) (hl : l < orbitCount p) {u v : Point}
    (hu : InBox p u) (hv : InBox p v) :
    entryDigit a (degree p) l (term p w j u v) =
      momentumEntry D (t*a^j) (vectorOfPoint p u) (vectorOfPoint p v)
        (vectorOfPoint p (Formula.point p l))
        (outputPair g (vectorOfPoint p u) (vectorOfPoint p v)) := by
  let c := (transform p w u v).1
  let e := (transform p w u v).2
  have criterion := representative_iff hp (output_in_box hp w hu v) l hl
  have step := phase_digit hp D a poly psi j u v c e
  rw [mat u v hu hv,tw]
  change entryDigit a (degree p) l
    (if rep p c then weight p j (residue p (dot e c) (dot v u)) <<< (degree p * index p c)
     else 0) = _
  rw [momentumEntry]
  dsimp only
  simp only [← criterion]
  by_cases ok : rep p c = true
  · rw [ite_eq_left ok,entry_shift a step.1,step.2]
    simp [c,e,show rep p (transform p w u v).1 = true from ok]
  rw [ite_eq_right ok,entry_zero]
  simp [show ¬rep p (transform p w u v).1 = true from ok]

end
end ACSP.Hurwitz.FiniteModel
