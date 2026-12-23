import ACSP.AmpleCubicDilation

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

open Snapper

/-- Riemann–Roch only for ample classes, and the index theorem. -/
structure AmpleLaws (X : Over (Spec (CommRingCat.of k))) [GrpObj X]
    [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] : Prop where
  index : ∀ {A : Type} [AddCommGroup A] (P : PicardSystem X.left A) (h : A),
    ample (P.rep h) → ∀ a : A, ∀ p : Polynomial ℝ,
    (∀ n : ℕ, p.eval (n:ℝ) = (coherentEuler X.hom (numericalDimension X) (P.rep (n • h + a)) : ℝ)) →
    p.eval 0 ≠ 0 → ∀ i : ℕ, i ≠ positiveRoots p → Subsingleton (sheafCohomology (P.rep a) i)
  rr : ∀ {A : Type} [AddCommGroup A] (P : PicardSystem X.left A)
    (S : PicardProducts X) (D : DualVariety P S), ampleRR D

structure AmpleInputs (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] : Prop where
  laws : ∀ (X : Over (Spec (CommRingCat.of k))) [GrpObj X] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left], HasAmple X → AmpleLaws X
  dual : HasDual k

/-- The proof on X uses I.1 only on X and finite étale images of X. -/
structure AmpleOn (X : Over (Spec (CommRingCat.of k))) [CharP k 2] [IsAlgClosed k] : Prop where
  here : ∀ [GrpObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left],
    HasAmple X → AmpleLaws X
  laws : ∀ [GrpObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    {A : Type} [AddCommGroup A] (P : PicardSystem X.left A) (_S : PicardProducts X),
    ClassicalCohomology X → ∀ a : A, (invariants k).principal (X := X) (P.rep a) →
    P.pullClass P (inverseMap X) a = a →
    ∀ {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y] [IsProper Y.hom]
    [AlgebraicGeometry.IsIntegral Y.left] (f : X ⟶ Y) [IsFinite f.left] [Etale f.left]
    [Surjective f.left], HasAmple Y → AmpleLaws Y
  dual : HasDual k

theorem AmpleInputs.restrictTo (laws : AmpleInputs k) (X : Over (Spec (CommRingCat.of k))) :
    AmpleOn X where
  here := by intros; apply laws.laws; assumption
  laws := by
    intro _ _ _ _ _ _ _ _ _ _ _ Y _ _ _ f _ _ _
    exact laws.laws Y
  dual := laws.dual

theorem AmpleOn.principal (laws : AmpleOn X) (P : PicardSystem X.left A)
    (a : A) (pr : (invariants k).principal (X := X) (P.rep a))
    (deg : dilation X) : ClassicalCohomology X := by
  have u := laws.here ⟨_,pr.1⟩
  refine IndexCohomology.classical ⟨Finiteness.line_finite X pr.1,u.index,?_⟩
  intro B _ Q T E b
  obtain ⟨h,⟨e⟩⟩ := Q.onto _ (P.line a)
  have q : (invariants k).principal (X := X) (Q.rep h) := by
    refine ⟨⟨A,_,P,a,⟨e.symm⟩,(ample_iff P _).mp pr.1⟩,?_⟩
    intro _ C _ R c i
    exact pr.2 R c ⟨e ≪≫ i.some⟩
  exact principal_rr E (u.rr Q T E) deg h q b

theorem AmpleOn.principal_law (laws : AmpleOn X) (univ : poincareExistence k)
    (P : PicardSystem X.left A) (a : A) (pr : (invariants k).principal (X := X) (P.rep a))
    (deg : dilation X) : AbelianIndexLaw (invariants k) X where
  finite := (laws.principal P a pr deg).finite
  principal_ample _ pol := pol.1
  powers R b := ample_power R b
  polynomial := (laws.principal P a pr deg).polynomial
  index := (laws.principal P a pr deg).index
  rr Q h pol := by
    have := PrimeProduct.commutes X 2
    obtain ⟨_,_,_,⟨S⟩⟩ := LineHom.picardGroupFunctor.varieties univ X
    obtain ⟨D⟩ := laws.dual Q S
    exact (laws.principal P a pr deg).relative D h pol

theorem AmpleInputs.principal (laws : AmpleInputs k) (P : PicardSystem X.left A)
    (a : A) (pr : (invariants k).principal (X := X) (P.rep a))
    (deg : dilation X) : ClassicalCohomology X :=
  (laws.restrictTo X).principal P a pr deg

theorem AmpleInputs.principal_law (laws : AmpleInputs k) (univ : poincareExistence k)
    (P : PicardSystem X.left A) (a : A) (pr : (invariants k).principal (X := X) (P.rep a))
    (deg : dilation X) : AbelianIndexLaw (invariants k) X :=
  (laws.restrictTo X).principal_law univ P a pr deg

end
end ACSP.Polarization

