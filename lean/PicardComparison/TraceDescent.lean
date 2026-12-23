import CoefficientComparison
import ACSP.AmpleInputs
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LocallyNoetherian.FiniteFlatTrace
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.TraceCohomologyVanishing

/-! # Descent of vanishing by normalized trace

The odd degree is a unit even though the ground field has characteristic two.
A splitting on the structure sheaf induces one on every line bundle.
-/
namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem FiniteDegree
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open Zariski.CohomologyFunctor.ZariskiCohomology Coefficient.ModulePresheaf
open Snapper
noncomputable section
set_option maxHeartbeats 2200000
variable {k : Type} [Field k] [CharP k 2]
    {X Y : Over (Spec (CommRingCat.of k))}
    [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]

theorem trace_descent (f : X ⟶ Y) [IsFinite f.left] [Etale f.left] [Surjective f.left]
    (odd : Odd (degree f.left))
    {A B : Type} [AddCommGroup A] [AddCommGroup B] (P : PicardSystem X.left A)
    (Q : PicardSystem Y.left B) (b : B) (i : ℕ)
    (hz : Subsingleton (sheafCohomology (P.rep (Q.pullClass P f.left b)) i)) :
    Subsingleton (sheafCohomology (Q.rep b) i) := by
  have := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : Y.left.IsSeparated := by
    rw [Scheme.isSeparated_iff,← terminal.comp_from Y.hom]
    infer_instance
  have unit : IsUnit (degree f.left : Γ(Y.left,⊤)) := by
    have h : (degree f.left : k) = 1 := by
      obtain ⟨m,hm⟩ := odd
      rw [hm,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_mul,Nat.cast_one,zero_add]
    simpa only [map_natCast] using
      (show IsUnit (degree f.left : k) from h.symm ▸ isUnit_one).map (schemeCoefficientMap Y.hom)
  obtain ⟨u,hu⟩ := unit
  have hs := LocallyNoetherian.FiniteFlatTrace.locallyNoetherianFiniteFlat_structureUnit_splitMono
    f.left (fun y => (degree_eq f.left y).symm) u hu
  let L := asLineBundle _ (Q.line b)
  have spl := LineBundle.TraceRetraction.lineBundle_pullbackUnit_splitMono_of_structureUnit_splitMono
    f.left L hs
  let p := f.left ≫ Y.hom
  have up : Subsingleton (sheafGroup p (L.pullback f.left).sheaf i) := by
    have : Subsingleton (sheafGroup p (P.rep (Q.read P f.left b)) i) := hz
    exact (cohomologyIso p i (Q.comparison P f.left b)).injective.subsingleton
  have z := Affine.TraceCohomologyVanishing.affine_lineBundle_cohomology_vanishes_of_pullback
    f.left Y.hom L spl i
    (ModuleCat.isZero_iff_subsingleton.mpr (coefficientEquiv p _ i).surjective.subsingleton)
  have : Subsingleton ((coefficientCohomologyFunctor (schemeCoefficientMap Y.hom) i).obj L.sheaf) :=
    ModuleCat.isZero_iff_subsingleton.mp z
  exact (coefficientEquiv Y.hom L.sheaf i).injective.subsingleton

end
end ACSP.Polarization
#print axioms ACSP.Polarization.trace_descent
