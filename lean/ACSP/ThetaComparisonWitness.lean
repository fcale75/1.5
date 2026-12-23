import ACSP.ThetaOddTangent

namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Arithmetic.HamiltonSplit TateQuotient CurveMap FiniteDegree
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000
variable {k : Type} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [GrpObj Y] {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {P : PicardSystem X.left A} {Q : PicardSystem Y.left B}
    {S : PicardProducts X} {T : PicardProducts Y}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
attribute [local instance] DualVariety.grp DualVariety.proper DualVariety.integral
  DualVariety.groupW PicardProducts.c PicardProducts.a
variable (D : DualVariety P S) (E : DualVariety Q T)
variable [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
variable [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]

open Inversion.Index OddCohomology

/-- All the translation families use the same embedding of the dual. -/
theorem DualVariety.common_embedding :
    ∃ j : D.B ⟶ S.universal.parameter, IsClosedImmersion j.left ∧
      ∀ a : A, Classifies S.universal.bundle P S.double (translationFamily P S.double a)
        (D.polar a ≫ j) := by
  obtain ⟨j,close,hj⟩ := D.closed
  refine ⟨j,close,fun a => ?_⟩
  apply S.universal.translation
  intro z
  rw [← D.polar_eval]
  obtain ⟨w,e⟩ := D.points.surjective (z ≫ D.polar a)
  rw [← e]
  exact ⟨(hj w.toAdd).some ≪≫ eqToIso (congrArg P.rep (D.cl_point w.toAdd).symm)⟩

include D in
theorem DualVariety.comparison_witness [IsCommMonObj X] [IsCommMonObj Y]
    (a : A) (pr : (invariants k).principal (X := X) (P.rep a))
    (sym : P.pullClass P (inverseMap X) a = a)
    (p : X ⟶ Y) [IsMonHom p] (g : Y ⟶ X) [IsMonHom g]
    (n : ℕ) (pg : p ≫ g = (𝟙 X)^n) (gp : g ≫ p = (𝟙 Y)^n) (b : B) :
    ∃ (L : (Y ⨯ E.B).left.Modules) (M : Y.left.Modules),
      locallyFreeOne L ∧ locallyFreeOne M ∧
      Nonempty (TensorPairing
        ((Scheme.Modules.pullback (prod.map (𝟙 Y) (E.polar b)).left).obj L)
        ((Scheme.Modules.pullback (prod.snd : Y ⨯ Y ⟶ Y).left).obj M)
        ((Scheme.Modules.pullback ((prod.fst : Y ⨯ Y ⟶ Y) * prod.snd).left).obj (Q.rep b))) ∧
      ∀ {W : Over (Spec (CommRingCat.of k))} (x : W ⟶ Y), x^n = x → trivialAt L x → x = 1 := by
  obtain ⟨j,hj,cl⟩ := E.common_embedding
  obtain ⟨C,_,⟨R⟩⟩ := LineHom.picardGroupFunctor.classes (Y ⨯ E.B).left
  obtain ⟨d,hd⟩ := comparison_pairing T.universal Q T.double R j (E.polar b) b (cl b)
  refine ⟨R.rep (comparisonClass T.universal Q R j b),Q.rep d,R.line _,Q.line _,hd,?_⟩
  intro W x fixed hx
  obtain ⟨G,_,⟨U⟩⟩ := LineHom.picardGroupFunctor.classes W.left
  obtain ⟨F,_,⟨V⟩⟩ := LineHom.picardGroupFunctor.classes (Y ⨯ W).left
  apply DualVariety.separate_odd D E a pr sym p g n pg gp x fixed
  exact trivialAt.killed T.universal Q T.double R j U V b _ x hx _ (cl _)

end
end ACSP.Polarization
