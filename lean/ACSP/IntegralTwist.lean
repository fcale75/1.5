import ACSP.BallPhases

/-!
# An integral conjugating matrix on the marked ball

We separate the change of coordinates of determinant one from
the diagonal matrix of the given determinant.
-/
namespace ACSP.Sp.Line
open Matrix
noncomputable section
variable {P : Type} [Field P] {O : Subring P}

theorem integral_twist (a : Pˣ) (ha : a.val ∈ O) (hi : a.inv ∈ O)
    {g : SL P} (hg : g ∈ integralMatrices O) :
    twist a g ∈ integralMatrices O := by
  intro i j
  change (change a g).val i j ∈ O
  fin_cases i <;> fin_cases j
  · exact hg 0 0
  · exact O.mul_mem ha (hg 0 1)
  · exact O.mul_mem hi (hg 1 0)
  · exact hg 1 1

theorem twist_diag (a d : Pˣ) : twist a (diag d) = diag d := by
  apply Subtype.ext
  change (change a (diag d)).val = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [change,diag]

theorem factor_integral (a : Pˣ) (hi : a.inv ∈ O)
    (B : (Matrix (Fin 2) (Fin 2) P)ˣ) (det : B.val.det = a.val)
    (integral : ∀ i j, B.val i j ∈ O) {p : SL P → SL P}
    (conj : ∀ g, (p g).val * B.val = B.val * g.val) :
    ∃ h ∈ integralMatrices O, ∀ g, h⁻¹ * p g = twist a g * h⁻¹ := by
  obtain ⟨h,mem,e⟩ := remove_det O a 1 hi O.one_mem B.val integral (by simpa using det)
  rw [Units.val_one,one_smul] at e
  refine ⟨h,mem,fun g => ?_⟩
  apply Subtype.ext
  apply B.isUnit.mul_left_inj.mp
  have cancel : (h⁻¹).val * h.val = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel,Matrix.SpecialLinearGroup.coe_one]
  have e' : (h⁻¹).val * B.val = scale a := by rw [e,← mul_assoc,cancel,one_mul]
  rw [Matrix.SpecialLinearGroup.coe_mul,mul_assoc,conj,← mul_assoc,e',
    Matrix.SpecialLinearGroup.coe_mul,mul_assoc (twist a g).val,e',scale_twist]

end
end ACSP.Sp.Line

namespace ACSP.Sp.ThreeVariables
open Line Axis
noncomputable section
variable {P k : Type} [Field P] [Field k] [TopologicalSpace P]
    [IsTopologicalRing P] [NeZero (2:P)] [LocallyCompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P] {ψ : P → kˣ} {c : P}
    (M : ThreeVariables ψ c) (D : CharacterData ψ) [IsLocalRing D.O]
    (nc : c ≠ 0) {a : SL P →* GroupSp (Fin 3) P} (ha : ActsOnPair 2 a)
    (cl : IsClopen (D.O : Set P)) (triv : ∀ r ∈ D.O, ψ r = 1) (half : (2:P)⁻¹ ∈ D.O)

include triv half in
theorem integral_fixed (hc : c ∈ D.O) (hci : c⁻¹ ∈ D.O) {g : SL P}
    (hg : g ∈ Line.integralMatrices D.O) :
    let _ := D.compact
    M.unary D nc ha g (ball k D.O cl) = ball k D.O cl := by
  let _ := D.compact
  have mem : g ∈ integral D.O (Units.mk0 c nc) :=
    (integral_iff _ _ _).mpr (integral_twist _ hc hci hg)
  exact M.spherical (c := Units.mk0 c nc) D ha triv half _ (fun x h =>
    by_contra fun off => h (ball_off D.O cl off)) (ball_period D.O cl) _ mem

end
end ACSP.Sp.ThreeVariables
