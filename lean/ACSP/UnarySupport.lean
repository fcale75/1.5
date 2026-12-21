import ACSP.UnaryAction

/-!
# Periods give support bounds for the one-variable Weyl element

At the transverse point (1,0), a change of variables translates
the last variable by r. At (−1,0) it translates by −r. Exchanging
the last pair turns this operation into multiplication by the
character of 2crx. This avoids a Fourier integral.
-/
namespace ACSP.Sp.ThreeVariables
open Matrix Hermitian.QuaternionModel Shear Slices Weil Axis
open scoped Matrix
noncomputable section
variable {P k : Type*} [Field P] [Field k] [TopologicalSpace P] [IsTopologicalRing P]
    [NeZero (2:P)] [LocallyCompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    {ψ : P → kˣ} {c : P} (M : ThreeVariables ψ c)
    (D : CharacterData ψ) (nc : c ≠ 0)
    {a : Line.SL P →* GroupSp (Fin 3) P} (ha : ActsOnPair 2 a)

omit [NeZero (2:P)] [LocallyCompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    [IsTopologicalRing P] in
theorem shift_value (r : P) (f : Three k P) (x : P) (z : P × P) :
    (M.ω (levi (shift (i := 0) (j := 2) (by decide) r)) f).val (x,z) =
      f.val (x+r*z.1,z) := by
  rw [M.change,shift_column]
  apply congrArg f.val
  apply (column P).injective
  rw [LinearEquiv.apply_symm_apply]
  funext i
  fin_cases i <;> rfl

omit [NeZero (2:P)] [LocallyCompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    [IsTopologicalRing P] in
theorem phase_value (r : P) (f : Three k P) (x : P) :
    (M.ω (upper (Shear.row 0 2 r) (row_symmetric _ _ _)) f).val (x,1,0) =
      (ψ ((2*c*x)*r) : k) * f.val (x,1,0) := by
  rw [M.shear]
  have sym : (point c (column P (x,1,0))).IsSymm := by
    ext i j
    simp only [point,transpose_apply,of_apply]
    ring
  rw [row_trace sym]
  change (ψ (r * (2 * (c * 1 * x))) : k) * _ = _
  rw [mul_one,mul_comm r,← mul_assoc]

theorem period_phase (y : EvenSpace k P) (r : P)
    (per : ∀ x, y.val (x+r) = y.val x) (x : P) :
    (M.unary D nc ha (Line.weyl P) y).val x =
      (ψ ((2*c*x)*r) : k) * (M.unary D nc ha (Line.weyl P) y).val x := by
  let z : P × P := (1,0)
  have nz : z ≠ 0 := fun e => one_ne_zero (congrArg Prod.fst e)
  obtain ⟨h,one⟩ := bump k z nz
  let f : Three k P := sectionAt ⟨h.val,h.property.1,h.property.2.1⟩ y
  have e (s) : f.val (s,z) = y.val s := by
    change y.val s * h.val z = _
    rw [one,mul_one]
  have en (s) : f.val (s,-z) = y.val s := by
    change y.val s * h.val (-z) = _
    rw [h.property.2.2.1,one,mul_one]
  let L := levi (shift (i := 0) (j := 2) (by decide) r)
  have ep (s) : (M.ω L f).val (s,z) = y.val s := by
    unfold L
    rw [M.shift_value,e,show r*z.1 = r from mul_one r,per]
  have em (s) : (M.ω L f).val (s,-z) = y.val s := by
    unfold L
    rw [M.shift_value,en,show r*(-z).1 = -r by simp [z]]
    exact (show y.val (s + -r) = y.val s by simpa using (per (s + -r)).symm)
  have left := M.same_slices D nc ha (Line.weyl P) (M.ω L f) z y ep em x
  have right := M.same_slices D nc ha (Line.weyl P) f z y e en x
  unfold L at left
  rw [Line.weyl_eq ha,← LinearEquiv.mul_apply,← map_mul,exchange_shift,map_mul,
    LinearEquiv.mul_apply] at left
  rw [Line.weyl_eq ha] at right
  exact left.symm.trans ((M.phase_value r _ x).trans (congrArg ((ψ ((2*c*x)*r) : k) * ·) right))

theorem weyl_support (y : EvenSpace k P) (per : ∀ r ∈ D.O, ∀ x, y.val (x+r) = y.val x)
    (x : P) (hx : (M.unary D nc ha (Line.weyl P) y).val x ≠ 0) : 2*c*x ∈ D.O := by
  apply D.conductor
  intro r
  apply Units.ext
  apply mul_right_cancel₀ hx
  rw [Units.val_one,one_mul]
  exact (M.period_phase D nc ha y r.val (per r.val r.property) x).symm

end
end ACSP.Sp.ThreeVariables
