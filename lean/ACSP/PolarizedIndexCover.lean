import ACSP.CoherentQuotientIndex

/-! # The index data on an isogenous variety, using actual cohomology dimensions -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap Index
noncomputable section
variable {k I Pic R : Type} [Field k] [Fintype I] [DecidableEq I]
    [AddCommGroup Pic] [Ring R] {incl : Matrix I I ℤ →+* R}
    {T Z : Over (Spec (CommRingCat.of k))} [GrpObj T] {D : PowerRR incl Pic}
set_option maxHeartbeats 2400000

structure PolarizedIndex (T Z : Over (Spec (CommRingCat.of k))) [GrpObj T]
    (D : PowerRR incl Pic) where
  B : Type
  C : Type
  A : Type
  [b : AddCommGroup B]
  [c : AddCommGroup C]
  [a : AddCommGroup A]
  power : PicardSystem T.left Pic
  quotient : PicardSystem Z.left B
  double : PicardSystem (T ⨯ T).left C
  triple : PicardSystem (T ⨯ T ⨯ T).left A
  cube : PicardSystem.faces double triple
  symmetric : power.pullClass power (inverseMap T) D.principal = D.principal
  euler : CoherentIndex T Z D power quotient

namespace PolarizedIndex
attribute [local instance] b c a
variable [IsAlgClosed k] [IsCommMonObj T] [GrpObj Z] [IsProper T.hom]
    [IsProper Z.hom] [AlgebraicGeometry.IsIntegral T.left] (H : PolarizedIndex T Z D)

def cover : MumfordCover T Z D H.power.rep where
  h := dimension Z.hom
  bound := Fintype.card I + 1
  vanish := by
    intro L line n
    have := H.euler.finite L line n
    exact dimension_zero Z.hom L n
  degree := H.euler.degree
  scale := by
    intro f fin et sur L line d up
    obtain ⟨b,⟨i⟩⟩ := H.quotient.onto L line
    have eq : H.quotient.pullClass H.power f.left b = d :=
      (H.quotient.pull_iff H.power _ _ _).mpr
        ⟨(Scheme.Modules.pullback f.left).mapIso i.symm ≪≫ up.some⟩
    rw [← eq,H.euler.pull_euler f fin et sur,← coherentEuler_iso Z.hom _ i]
    rfl
  polynomial := H.euler.upstairs
  index := by
    intro f fin et sur L line d up p eval nz n ne
    obtain ⟨b,⟨i⟩⟩ := H.quotient.onto L line
    have eq : H.quotient.pullClass H.power f.left b = d :=
      (H.quotient.pull_iff H.power _ _ _).mpr
        ⟨(Scheme.Modules.pullback f.left).mapIso i.symm ≪≫ up.some⟩
    obtain ⟨m,hm,h,hp⟩ := H.power.descends_multiple H.quotient H.double H.triple H.cube
      f D.principal H.symmetric
    rw [← eq] at eval
    have van := H.euler.index_pull f fin et sur b h m hm hp p eval nz n ne
    exact ((forgetGroup Z.hom L n).symm.trans
      ((cohomologyIso Z.hom n i).toEquiv.trans (forgetGroup Z.hom _ n))).subsingleton_congr.mpr van

theorem first [CharP k 2] : H.cover.firstDimension := by
  intro L line
  have := H.euler.finite L line 1
  let e := (degreeOne Z.hom L).symm
  exact ⟨FiniteDimensional.of_injective e.toLinearMap e.injective,e.finrank_eq⟩

end PolarizedIndex
end
end ACSP.Inversion.ProjectivePair.Cech
