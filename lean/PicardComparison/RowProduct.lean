import RowTensor
import OriginExternal

/-! # Cohomology of an external product is concentrated in the sum of the two degrees -/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem Euler
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open SingleRow
noncomputable section
set_option maxHeartbeats 2200000

variable {k : Type} [Field k]
    {X Y : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom]
    [IsProper Y.hom]
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (P : PicardSystem X.left A) (Q : PicardSystem Y.left B)

    {Z : Over (Spec (CommRingCat.of k))}
    [IsProper Z.hom]
    {T : Type} [AddCommGroup T] (R : PicardSystem Z.left T)


theorem concentrated_external (u : Y ⟶ X) (v : Y ⟶ Z)
    (sq : IsPullback u.left v.left X.hom Z.hom) (a : A) (b : T) (s t : ℕ)
    (ha : ∀ i, i ≠ s → Subsingleton (sheafCohomology (P.rep a) i))
    (hb : ∀ i, i ≠ t → Subsingleton (sheafCohomology (R.rep b) i)) :
    ∀ i, i ≠ s+t → Subsingleton
      (sheafCohomology (Q.rep (P.pullClass Q u.left a + R.pullClass Q v.left b)) i) := by
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : X.left.IsSeparated := by
    rw [Scheme.isSeparated_iff,← terminal.comp_from X.hom]
    infer_instance
  have := QuasiCompact.compactSpace_of_compactSpace Z.hom
  have : Z.left.IsSeparated := by
    rw [Scheme.isSeparated_iff,← terminal.comp_from Z.hom]
    infer_instance
  have : Y.left.IsSeparated := by
    rw [Scheme.isSeparated_iff,← terminal.comp_from Y.hom]
    infer_instance
  let L := asLineBundle _ (P.line a)
  let N := asLineBundle _ (R.line b)
  let M := (L.pullback u.left).tensor (N.pullback v.left)
  obtain ⟨m,V,av,fv,cv⟩ := L.exists_finite_affine_frames
  obtain ⟨n,U,au,fu,cu⟩ := N.exists_finite_affine_frames
  have hv : iSup V = ⊤ := le_antisymm le_top fun x _ => TopologicalSpace.Opens.mem_iSup.mpr (cv x)
  have hu : iSup U = ⊤ := le_antisymm le_top fun z _ => TopologicalSpace.Opens.mem_iSup.mpr (cu z)
  have van := tensor_cover sq L N V hv av fv U hu au fu s t
    (fun i ne => (vanishing_coefficient X.hom _ _).mp (ha i ne))
    (fun i ne => (vanishing_coefficient Z.hom _ _).mp (hb i ne))
  intro i ne
  have zero : Subsingleton (sheafGroup Y.hom M.sheaf i) :=
    (vanishing_coefficient Y.hom _ _).mpr (van i ne)
  exact (cohomologyIso Y.hom i (externalIso P R Q u.left v.left a b)).toEquiv.subsingleton_congr.mp zero

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.concentrated_external
