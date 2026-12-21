import ACSP.ProperGroupRigidity
import ACSP.PicardFromCube
import ACSP.OddSymmetricPull

/-! # Descent of a positive multiple of a symmetric class through an étale quotient -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap OddCohomology
noncomputable section
variable {k A B C D : Type} [Field k] [IsAlgClosed k] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D]
    {T Z : Over (Spec (CommRingCat.of k))} [GrpObj T] [IsCommMonObj T] [GrpObj Z]
    [IsProper T.hom] [IsProper Z.hom] [AlgebraicGeometry.IsIntegral T.left]
    (P : PicardSystem T.left A) (Q : PicardSystem Z.left B)
    (S : PicardSystem (T ⨯ T).left C) (U : PicardSystem (T ⨯ T ⨯ T).left D)
    (cube : faces S U)
set_option maxHeartbeats 2000000

include cube in
theorem descends_multiple (f : T ⟶ Z) [IsFinite f.left] [Etale f.left] [Surjective f.left]
    (a : A) (symm : P.pullClass P (inverseMap T) a = a) :
    ∃ (m : ℕ) (_ : 0 < m) (b : B), Q.pullClass P f.left b = m • a := by
  obtain ⟨n,hn,g,fac⟩ := Rigidity.factor f
  refine ⟨n^2,pow_pos hn _,P.pullClass Q g.left a,?_⟩
  rw [← P.pull_comp Q P g.left f.left a,← Over.comp_left,fac]
  exact (P.values S U cube a).symmetric_class P.faithful (P.pullbacks S U cube a)
    ((P.pull_iff P _ a a).mp symm) n

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
