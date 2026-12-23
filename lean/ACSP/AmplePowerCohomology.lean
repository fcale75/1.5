import ACSP.AmpleCoverRR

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

omit [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [IsProper Y.hom]
    [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsIntegral Y.left] in
theorem power_dilation [IsCommMonObj X] {J : Type} [Fintype J] (p : J → (X ⟶ Y))
    [∀ j, IsMonHom (p j)] (d : PowerDegree p) (agree : d.deg = (invariants k).degree)
    (dim : numericalDimension X = Fintype.card J) : dilation X := by
  intro n _
  have := power_hom (X := X) n
  have e := d.diagonal (fun _ => (n : ℤ)) ((𝟙 X)^n) (by
    intro j
    rw [pow_comp,Category.id_comp,zpow_natCast])
  rw [agree,Finset.prod_const,Finset.card_univ,← pow_mul,Nat.mul_comm,pow_mul] at e
  rw [dim]
  change (degree ((𝟙 X)^n : X ⟶ X).left : ℤ) = _ at e
  exact_mod_cast e

include D in
theorem AmpleOn.quotient (laws : AmpleOn X) (cx : ClassicalCohomology X)
    (f : X ⟶ Y) [IsFinite f.left] [Etale f.left] [Surjective f.left]
    (a : A) (pr : (invariants k).principal (X := X) (P.rep a))
    (sym : P.pullClass P (inverseMap X) a = a)
    (finite : ∀ n : ℕ, 0 < n → IsFinite ((𝟙 X)^n : X ⟶ X).left)
    (amp : HasAmple Y) : ClassicalCohomology Y := by
  have cy := laws.laws P S cx a pr sym f amp
  have := PrimeProduct.commutes Y 2
  obtain ⟨_,h⟩ := amp
  refine IndexCohomology.classical ⟨Finiteness.line_finite Y h,cy.index,?_⟩
  intro B _ Q T E b
  exact transfer_rr D E cx cy f a pr sym finite b

end
end ACSP.Polarization

