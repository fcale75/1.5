import TensorComparison
import ACSP.EulerLargeTwist
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CohomologyPullbackIso
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CompactExternalAcyclicEuler

/-! # The Euler characteristic on an automorphism and on an external product -/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem Euler
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open CohomologyEulerCharacteristic
noncomputable section
set_option maxHeartbeats 2200000

variable {k : Type} [Field k] [IsAlgClosed k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (P : PicardSystem X.left A) (Q : PicardSystem Y.left B)

theorem chi_automorphism (e : X ≅ X) (a : A) :
    chi P (P.pullClass P e.hom.left a) = chi P a := by
  have : X.left.IsSeparated := by
    rw [Scheme.isSeparated_iff,← terminal.comp_from X.hom]
    infer_instance
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  let L := asLineBundle _ (P.line a)
  let M := L.pullback e.hom.left
  unfold chi
  erw [← coherentEuler_iso X.hom _ (P.comparison P e.hom.left a),
    euler_coefficient (Y := X) (line_of_bundle M),euler_coefficient (Y := X) (P.line a)]
  have h : coefficientEulerCharacteristic (e.hom.left ≫ X.hom) M.sheaf =
      coefficientEulerCharacteristic X.hom L.sheaf := by
    apply finsum_congr
    intro i
    exact congrArg (fun d : ℕ => (-1 : ℤ)^i * (d:ℤ))
      (CohomologyPullbackIso.lineBundleCohomologyPullbackIso e.hom.left X.hom L i).toLinearEquiv.finrank_eq
  rw [Over.w] at h
  exact h

theorem chi_product (u v : Y ⟶ X) (sq : IsPullback u.left v.left X.hom X.hom)
    (a b : A) (va : ∀ q, Subsingleton (sheafCohomology (P.rep a) (q + 1)))
    (vb : ∀ q, Subsingleton (sheafCohomology (P.rep b) (q + 1))) :
    chi Q (P.pullClass Q u.left a + P.pullClass Q v.left b) = chi P a * chi P b := by
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : X.left.IsSeparated := by
    rw [Scheme.isSeparated_iff,← terminal.comp_from X.hom]
    infer_instance
  have : Y.left.IsSeparated := by
    rw [Scheme.isSeparated_iff,← terminal.comp_from Y.hom]
    infer_instance
  let L := asLineBundle _ (P.line a)
  let N := asLineBundle _ (P.line b)
  let M := (L.pullback u.left).tensor (N.pullback v.left)
  have h := CompactExternalAcyclicEuler.fieldExternal_euler_of_positive_vanishing_of_compact
    sq L N (fun q => (vanishing_coefficient X.hom _ _).mp (va q))
      (fun q => (vanishing_coefficient X.hom _ _).mp (vb q))
  rw [Over.w] at h
  unfold chi
  erw [← coherentEuler_iso Y.hom _ (externalIso P P Q u.left v.left a b),
    euler_coefficient (Y := Y) (line_of_bundle M),euler_coefficient (Y := X) (P.line a),
    euler_coefficient (Y := X) (P.line b)]
  exact h

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.chi_product
#print axioms ACSP.Polarization.Snapper.chi_automorphism
