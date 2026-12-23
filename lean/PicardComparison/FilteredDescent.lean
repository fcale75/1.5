import Copies
import OriginExternal
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.PushforwardAllCohomology

/-! # Cohomology descent for a finite morphism with filtered direct image -/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem FiniteDegree
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open Zariski.CohomologyFunctor.ZariskiCohomology Coefficient.ModulePresheaf
noncomputable section
set_option maxHeartbeats 2200000
variable {k : Type} [Field k] [IsAlgClosed k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj Y] [IsProper Y.hom]
    [AlgebraicGeometry.IsIntegral Y.left]
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (P : PicardSystem X.left A) (Q : PicardSystem Y.left B) (f : X ⟶ Y) [IsFinite f.left]

theorem filtered_descent (b : B)
    (pieces : Copies (Q.rep b) ((Scheme.Modules.pushforward f.left).obj
      ((Scheme.Modules.pullback f.left).obj (Q.rep b))))
    (q : ℕ) (up : ∀ i, i ≠ q →
      Subsingleton (sheafCohomology (P.rep (Q.pullClass P f.left b)) i)) :
    ∀ i, i ≠ q → Subsingleton (sheafCohomology (Q.rep b) i) := by
  have := QuasiCompact.compactSpace_of_compactSpace Y.hom
  have : Y.left.IsSeparated := by
    rw [Scheme.isSeparated_iff,← Limits.terminal.comp_from Y.hom]
    infer_instance
  let L := asLineBundle _ (Q.line b)
  let N := L.pullback f.left
  have : N.sheaf.IsQuasicoherent := N.isQuasicoherent
  obtain ⟨m,U,aff,_,cov⟩ := L.exists_finite_affine_frames
  have hu : iSup U = ⊤ := le_antisymm le_top fun y _ => Opens.mem_iSup.mpr (cov y)
  apply pieces.descend Y.hom q (numericalDimension Y)
  · intro i hi
    exact above_dimension (X := Y) (Q.line b) i hi
  · intro i ne
    have z : Subsingleton (sheafGroup X.hom N.sheaf i) :=
      (cohomologyIso X.hom i (Q.comparison P f.left b)).toEquiv.subsingleton_congr.mpr (up i ne)
    have h := Affine.PushforwardAllCohomology.affineCover_pushforward_allCohomology_vanish
      f.left (schemeCoefficientMap Y.hom) N.sheaf U hu aff i
      ((vanishing_coefficient X.hom _ _).mp z)
    exact (vanishing_coefficient Y.hom _ _).mpr h

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.filtered_descent
