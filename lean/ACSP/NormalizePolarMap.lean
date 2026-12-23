import ACSP.PrincipalMapIso

/-! # Identifying the dual of a principally polarized variety with the variety itself -/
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

theorem DualVariety.normalize (a : A) (pr : (invariants k).principal (X := X) (P.rep a))
    (dim : numericalDimension Y = numericalDimension X)
    (t : Y ⟶ D.B) [IsMonHom t] :
    ∃ (g : Y ⟶ X) (_ : IsMonHom g), degree g.left = degree t.left ∧
      ∀ y : pt ⟶ Y, P.pullClass P (rightTranslate (y ≫ g)).left a - a = D.cl (y ≫ t) := by
  have := D.principal_iso a pr
  let g := t ≫ inv (D.polar a)
  have eq : g ≫ D.polar a = t := by simp [g]
  have hg : IsMonHom g := by
    apply hom_of_origin
    apply (cancel_mono (D.polar a)).mp
    rw [Category.assoc,eq,one_comp,one_comp]
  refine ⟨g,hg,?_,?_⟩
  · have e := FiniteDegree.multiply dim D.dimension.symm g (D.polar a)
    have : IsIso (D.polar a).left := (Over.forget _).map_isIso (D.polar a)
    rw [eq,degree_iso (D.polar a).left,Nat.mul_one] at e
    exact e.symm
  · intro y
    rw [← D.polar_eval,Category.assoc,eq]

end
end ACSP.Polarization
