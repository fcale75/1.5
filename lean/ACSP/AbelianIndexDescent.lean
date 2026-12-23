import ACSP.AbelianIndexInputs

/-! # Using the downstairs index theorem with a descended ample class -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap Index
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve PicardSystem
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000
variable {k I A B R : Type} [Field k] [Fintype I] [DecidableEq I]
    [AddCommGroup A] [AddCommGroup B] [Ring R] {incl : Matrix I I ℤ →+* R}
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    {D : AbelianInvariants k}
    (P : PicardSystem X.left A) (Q : PicardSystem Y.left B) (M : PowerRR incl A)

def AbelianIndexLaw.descent (U : AbelianIndexLaw D X) (V : AbelianIndexLaw D Y)
    (cov : ∀ f : X ⟶ Y, IsFinite f.left → Etale f.left → Surjective f.left →
      AbelianCoverLaw D X Y f)
    (dim : D.dim X = Fintype.card I)
    (pol : D.principal (X := X) (P.rep M.principal))
    (chi : ∀ a, M.χ a = coherentEuler X.hom (D.dim X) (P.rep a)) :
    CoherentIndex X Y M P Q where
  finite := V.finite
  characteristic a := by rw [chi,dim]
  polynomial a := by
    rw [← dim]
    exact U.polynomial P M.principal (U.principal_ample _ pol) a
  degree := D.degree
  positive f fin et sur := (cov f fin et sur).positive
  scale f fin et sur b := by
    let H := cov f fin et sur
    rw [← dim]
    refine (coherentEuler_iso X.hom (D.dim X) (Q.comparison P f.left b)).symm.trans ?_
    rw [H.scale _ (Q.line b),H.dimension]
  index f fin et sur h eq b p eval nz n ne := by
    let H := cov f fin et sur
    obtain ⟨m,pos,mul⟩ := eq
    have a : D.ample (X := Y) (Q.rep h) := by
      apply H.ample _ (Q.line h) _ ⟨Q.comparison P f.left h⟩
      change D.ample (X := X) (P.rep (Q.pullClass P f.left h))
      rw [mul]
      exact U.powers P _ (U.principal_ample _ pol) m pos
    apply V.index Q h a b p _ nz n ne
    rw [← H.dimension,dim]
    exact eval

end
end ACSP.Inversion.ProjectivePair.Cech
