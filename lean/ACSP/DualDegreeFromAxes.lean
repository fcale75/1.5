import ACSP.AbelianDualDegrees

/-! # Restriction to the elliptic axes determines the dual morphism -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient.CurveMap
open Inversion HamiltonCurve ProjectivePair.Cech LocalFrameMap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
noncomputable section
open scoped Classical
variable {k J A B : Type} [Field k]
    [AddCommGroup A] [AddCommGroup B] [Fintype J] [DecidableEq J]
    {E P : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj P]
    {c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
set_option maxHeartbeats 2600000
open PicardSystem
variable {R : PicardSystem E.left B} (O : OriginClass c R)
    (Q : PicardSystem P.left A) (p : J → (P ⟶ E)) [∀ i, IsMonHom (p i)]
    (prod : IsLimit (Fan.mk (f := fun _ : J => E) P p))
variable {C : Type} [AddCommGroup C] {Z : Over (Spec (CommRingCat.of k))} [GrpObj Z]
    {D : AbelianInvariants k} {M : PicardSystem Z.left C} {S : PicardProducts Z}
    (L : AbelianDual D M S)
attribute [local instance] AbelianDual.grp AbelianDual.proper AbelianDual.integral
  AbelianDual.groupW
variable [IsAlgClosed k] [IsProper P.hom] [AlgebraicGeometry.IsIntegral P.left]
    (pol : D.principal (X := P) (Q.rep (powerOrigin O Q p)))
    (dim : D.dim P = D.dim Z)

include pol dim in
theorem degree_from_restrictions (f : P ⟶ Z) (hf : IsMonHom f)
    (g : L.B ⟶ P)
    (axis_eq : ∀ i w, M.pullClass R (axis p prod i ≫ f).left (L.incl w) =
      O.delta (c.symm (L.points (.ofAdd w) ≫ g ≫ p i)).toAdd) :
    D.degree g = D.degree f := by
  obtain ⟨u,_,deg,act⟩ := L.dual P Q _ pol dim f hf
  suffices g = u from this.symm ▸ deg
  apply proper_ext
  intro z
  obtain ⟨w,rfl⟩ := L.points.surjective z
  change L.points (.ofAdd w.toAdd) ≫ g = L.points (.ofAdd w.toAdd) ≫ u
  obtain ⟨x,hx⟩ := (labels c p prod).surjective (L.points (.ofAdd w.toAdd) ≫ u)
  rw [← hx]
  apply Fan.IsLimit.hom_ext prod
  intro i
  have h := axis_eq i w.toAdd
  rw [Over.comp_left,M.pull_comp Q R,act,← hx] at h
  have eq := O.injective ((powerOrigin_axis O Q p prod x.toAdd i).symm.trans h)
  change (L.points (.ofAdd w.toAdd) ≫ g) ≫ p i = tuple c p prod x ≫ p i
  rw [Category.assoc,coordinate,eq]
  exact (c.apply_symm_apply _).symm

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient.CurveMap
