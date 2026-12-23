import ACSP.GeometricDegreeLaws
import ACSP.DihedralPointDifference
import ACSP.IntegralGroupBaseChange

/-! # The dual of the identity and the principal polarization -/
namespace ACSP.CurveDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
open scoped Classical TensorProduct
variable {k : Type} [Field k] [IsAlgClosed k]
set_option maxHeartbeats 2400000
open MonObj Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem Index
open Arithmetic.Dihedral Arithmetic.HamiltonSplit TateQuotient CurveMap FiniteDegree
variable {E : Over (Spec (CommRingCat.of k))} [GrpObj E] [IsCommMonObj E]
    [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    {A : Type} [AddCommGroup A] (P : PicardSystem E.left A) (S : PicardProducts E)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

attribute [local instance] AbelianDual.grp AbelianDual.proper AbelianDual.integral
  AbelianDual.groupW

omit [IsCommMonObj E] in
theorem separates (L : LinePredicates k) (D : AbelianDual L.invariants P S)
    (a : A) (pr : L.principal (X := E) (P.rep a)) :
    Function.Injective (fun x : pt ⟶ E => changeAt P x a) := by
  obtain ⟨g,hg,d,eq⟩ := D.dual E P a pr rfl (𝟙 E) inferInstance
  rw [L.isogenies.id] at d
  change degree g.left = 1 at d
  obtain ⟨fin,flat,sur,_⟩ := of_nonzero (d.trans_ne one_ne_zero)
  have : IsLocallyNoetherian E.left := LocallyOfFiniteType.isLocallyNoetherian E.hom
  have : IsIso g.left := g.left.isIso_iff_finrank_eq.mpr (by
    ext y
    exact (degree_eq g.left y).symm.trans d)
  have : IsIso ((Over.forget _).map g) := inferInstanceAs (IsIso g.left)
  have : IsIso g := isIso_of_reflects_iso g (Over.forget _)
  have onto (x : pt ⟶ E) : ∃ w : D.W, D.points (.ofAdd w) ≫ g = x := by
    obtain ⟨w,hw⟩ := D.points.surjective (x ≫ inv g)
    exact ⟨w.toAdd,by change D.points w ≫ g = x; rw [hw,Category.assoc,IsIso.inv_hom_id,Category.comp_id]⟩
  have eval (w : D.W) : D.incl w = changeAt P (D.points (.ofAdd w) ≫ g) a := by
    have h := eq w
    rw [Over.id_left,P.pull_id] at h
    exact h
  intro x y h
  obtain ⟨u,rfl⟩ := onto x
  obtain ⟨v,rfl⟩ := onto y
  have e := D.inj ((eval u).trans (h.trans (eval v).symm))
  rw [e]

end
end ACSP.CurveDegree
