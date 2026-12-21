import ACSP.LineRootRestriction

/-! # Construct the first bundle from a nonzero section of the geometric root -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
open ACSP.Arithmetic.HamiltonSplit LocalFunctions LocalFrameMap
noncomputable section
variable {k P H : Type} [Field k] [AddCommGroup P] [AddCommGroup H]
    {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of k)}
    {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {E : H → X.Modules} {R : LocalFunctions k P} {a : H}
    {tr : P → (X ⟶ X)} {neg : X ⟶ X}
set_option maxHeartbeats 1600000
namespace RootRestriction
variable (D : RootRestriction E a tr neg)
    (B : PointFrames p r (E ((a+a)+(a+a)))) (g : PointFrames.Germs r R)
    (shift : ∀ x y, r y ≫ tr x = r (y+x)) (inv : ∀ x, r x ≫ neg = r (-x))

variable [AlgebraicGeometry.IsReduced X] [JacobsonSpace X]

include g shift inv in
theorem first_bundle (prod : ProductLaw R) (see : prod.Seesaw (D.fourth B)) :
    ∃ Q : LocalFunctions.FirstBundle k P, Q.functions = R ∧ Q.functions.Same Q.M B.coordinates := by
  obtain ⟨s,hs⟩ := D.effective
  let A := D.frames B a
  let Q : LocalFunctions.FirstBundle k P := {
    functions := R
    N := D.root B
    s := A.toFunctions g A.compatible_coordinates s
    nz := A.nonzero_section g s hs
    square := D.square B g shift
    regular_nsmul := prod.regular_nsmul
    regular_neg := by
      simpa only [Function.comp_def,id_eq,zero_sub] using
        prod.sub.comp (prod.pair (regular_const R R 0) (regular_id R))
    symmetric := D.inversion B g inv
    power := by
      intro n
      apply prod.power_formula _ n
      apply prod.addition see
      · exact R.same_mul (R.same_mul (D.inversion B g inv) (D.inversion B g inv))
          (R.same_mul (D.inversion B g inv) (D.inversion B g inv))
      · intro x
        have h := D.square B g shift x (-x)
        rw [add_neg_cancel,move_zero] at h
        have v : D.fourth B = D.root B ^ 4 := by
          unfold fourth
          rw [show 4 = 2 * 2 by decide,pow_mul,pow_two,pow_two]
        rw [v,move_pow,move_pow,← mul_pow,← mul_pow]
        exact h.powers 4 }
  exact ⟨Q,rfl,D.fourth_class B g⟩

end RootRestriction
end
end ACSP.Inversion.ProjectivePair.Cech
