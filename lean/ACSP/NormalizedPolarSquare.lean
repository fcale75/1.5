import ACSP.AmpleEulerHomogeneity

/-! # Symmetry of the homomorphism defined by a line bundle relative to a principal class -/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory TopologicalSpace Order MonObj
open Inversion.ProjectivePair Cech Cech.LocalFrameMap PicardSystem
noncomputable section
set_option maxHeartbeats 2400000
open scoped ENat
variable {k : Type} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "o" => IsLocalRing.closedPoint k
variable {A : Type} [AddCommGroup A] (P : PicardSystem X.left A)
attribute [local instance] PicardProducts.c PicardProducts.a
open FiniteDegree Inversion Arithmetic.HamiltonSplit TateQuotient CurveMap
variable [CharP k 2]

attribute [local instance] DualVariety.grp DualVariety.proper DualVariety.integral DualVariety.groupW
variable {P} {S : PicardProducts X} (D : DualVariety P S)

theorem polar_factor (h a : A) (pr : (invariants k).principal (X := X) (P.rep h)) :
    ∃ (g : X ⟶ X) (_ : IsMonHom g), g ≫ D.polar h = D.polar a := by
  obtain ⟨g,hg,_,act⟩ := D.normalize h pr rfl (D.polar a)
  refine ⟨g,hg,?_⟩
  apply proper_ext
  intro z
  apply D.cl_injective
  rw [← Category.assoc,D.polar_eval,act]

theorem transpose_factor (h a : A) (g : X ⟶ X) [IsMonHom g]
    (fac : g ≫ D.polar h = D.polar a) :
    D.polar h ≫ D.dual D g = D.polar a := by
  have := PrimeProduct.commutes X 2
  have rows (z : pt ⟶ X) :
      S.double.pullClass P (row X z).left (mixed S.double g P h) =
      S.double.pullClass P (row X z).left (mixed S.double (𝟙 X) P a) := by
    rw [mixed_row,mixed_row,Category.comp_id,← D.polar_eval,Category.assoc,fac,D.polar_eval]
  apply proper_ext
  intro x
  apply D.cl_injective
  rw [← Category.assoc,D.dual_eval,D.polar_eval,D.polar_eval]
  have e := column_difference P S.double S.universal P _ _ rows x 1
  rw [mixed_difference,mixed_difference,Over.id_left,P.pull_id] at e
  exact e

theorem degree_normalization (h a : A) (pr : (invariants k).principal (X := X) (P.rep h))
    (g : X ⟶ X) [IsMonHom g] (fac : g ≫ D.polar h = D.polar a) :
    degree g.left = degree (D.polar a).left := by
  have := D.principal_iso h pr
  have : IsIso (D.polar h).left := (Over.forget _).map_isIso (D.polar h)
  rw [← fac,FiniteDegree.multiply rfl D.dimension.symm,degree_iso (D.polar h).left,Nat.mul_one]

theorem pull_degree_square (h a : A) (pr : (invariants k).principal (X := X) (P.rep h))
    (g : X ⟶ X) [IsMonHom g] (fac : g ≫ D.polar h = D.polar a) :
    degree (D.polar (P.pullClass P g.left h)).left = degree (D.polar a).left ^ 2 := by
  rw [D.polar_pull D,transpose_factor D h a g fac,FiniteDegree.multiply rfl D.dimension.symm,
    degree_normalization D h a pr g fac,pow_two]

end
end ACSP.Polarization.Snapper
