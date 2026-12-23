import ACSP.EtaleDualDegree

/-! # The geometric inputs without a degree theorem for dual isogenies -/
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

open Inversion.Index

structure EtaleInputs (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] : Prop where
  index : ∀ (X : Over (Spec (CommRingCat.of k))) [GrpObj X] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left], ClassicalCohomology X
  scale : ∀ {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    [IsProper X.hom] [IsProper Y.hom] [AlgebraicGeometry.IsIntegral X.left]
    [AlgebraicGeometry.IsIntegral Y.left] (f : X ⟶ Y), IsFinite f.left →
    Etale f.left → Surjective f.left →
    ∀ L : Y.left.Modules, locallyFreeOne L →
    coherentEuler X.hom (numericalDimension X) ((Scheme.Modules.pullback f.left).obj L) =
      (degree f.left : ℤ) * coherentEuler Y.hom (numericalDimension Y) L
  dual : HasDual k

theorem EtaleInputs.scale_class
    (laws : EtaleInputs k) (P : PicardSystem X.left A) (Q : PicardSystem Y.left B)
    (f : X ⟶ Y) (fin : IsFinite f.left) (et : Etale f.left) (sur : Surjective f.left)
    (b : B) : coherentEuler X.hom (numericalDimension X) (P.rep (Q.pullClass P f.left b)) =
      (degree f.left : ℤ) * coherentEuler Y.hom (numericalDimension Y) (Q.rep b) :=
  (coherentEuler_iso X.hom _ (Q.comparison P f.left b)).symm.trans
    (laws.scale f fin et sur _ (Q.line b))

theorem HasDual.principalClosed (hd : HasDual k) : principalClosed (invariants k) := by
  intro Z _ _ _ A B _ _ R Q H a pr j hj
  obtain ⟨C,c,⟨T⟩⟩ := LineHom.picardGroupFunctor.classes (Z ⨯ Z ⨯ Z).left
  let U : PicardProducts Z := ⟨B,C,Q,T,H⟩
  obtain ⟨L⟩ := hd R U
  obtain ⟨i,cl,hi⟩ := L.closed
  have := PrimeProduct.commutes Z 2
  have eq : L.polar a ≫ i = j := by
    obtain ⟨ψ,_,uniq⟩ := H.universal R Q (translationFamily R Q a)
    apply Eq.trans _ (uniq j hj).symm
    apply uniq
    apply H.translation
    intro z
    rw [← L.polar_eval]
    obtain ⟨w,e⟩ := L.points.surjective (z ≫ L.polar a)
    rw [← e]
    exact ⟨(hi w.toAdd).some ≪≫ eqToIso (congrArg R.rep (L.cl_point w.toAdd).symm)⟩
  have := L.principal_iso a pr
  have : IsIso (L.polar a).left := (Over.forget _).map_isIso (L.polar a)
  rw [← eq,Over.comp_left]
  infer_instance

theorem EtaleInputs.index_law (laws : EtaleInputs k) (univ : poincareExistence k)
    (X : Over (Spec (CommRingCat.of k))) [GrpObj X] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left] : AbelianIndexLaw (invariants k) X where
  finite := (laws.index X).finite
  principal_ample _ pr := pr.1
  powers R a := ample_power R a
  polynomial := (laws.index X).polynomial
  index := (laws.index X).index
  rr P h pr := by
    have := PrimeProduct.commutes X 2
    obtain ⟨_,_,_,⟨S⟩⟩ := LineHom.picardGroupFunctor.varieties univ X
    obtain ⟨D⟩ := laws.dual P S
    exact (laws.index X).relative D h pr

end
end ACSP.Polarization
