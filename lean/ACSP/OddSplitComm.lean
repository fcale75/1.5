import ACSP.OddPartialInversions

/-! # A split subgroup of a commutative group scheme is commutative -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory MonObj
variable {k : Type} [Field k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    [IsCommMonObj X] {i : Y ⟶ X} [IsMonHom i] {p : X ⟶ Y}

theorem comm_of_split (split : i ≫ p = 𝟙 Y) : IsCommMonObj Y := by
  apply (isCommMonObj_iff_isMulCommutative _).mpr
  intro Z
  refine ⟨⟨fun a b => ?_⟩⟩
  have h : (a*b) ≫ i = (b*a) ≫ i := by
    rw [mul_comp,mul_comp,mul_comm]
  have e := congrArg (fun t => t ≫ p) h
  simpa only [Category.assoc,split,Category.comp_id] using e

end ACSP.Inversion.ProjectivePair.Cech.OddCohomology

