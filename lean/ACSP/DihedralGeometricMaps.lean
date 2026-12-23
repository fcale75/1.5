import ACSP.DihedralRealizes

/-! # Compatibility of the theta action with geometric pullbacks -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000

variable {k D O C : Type} [Field k] [DivisionRing D] [StarRing D]
    [Ring O] [StarRing O] [AddCommGroup C] {incl : OrderEmbedding O D} {m : ℕ}
    {B : PicardAction incl (Fin 3 ⊕ Fin m) C} (R : EllipticRows B)
    (U : PullbackSpaces B k) (d : AbelianInvariants k)
namespace ProductModel
variable {R U d} (G : ProductModel R U d)
local notation "J" => Fin 3 ⊕ Fin m
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
variable {Y : Type} [AddCommGroup Y] {n : ℕ}
open Scheme.Modules

theorem realizes_lift {b : C} {f : G.X ⟶ G.X} (t : G.BundleGroup b) (h : t.t = f.left) :
    G.realizes f (Motions.Pair.firstAction (G.first b) t).toLinearMap := by
  have iso := t.iso
  obtain ⟨z,u,he,v,hv⟩ := t
  change u = f.left at h
  subst h
  change IsIso f.left at iso
  obtain ⟨i,hi⟩ := iso_of_lift v
  refine ⟨i,fun x => ?_⟩
  rw [hi]
  exact Motions.Pair.onFirst_apply (G.first b)
    (show G.BundleGroup b from ⟨z,f.left,he,v,hv⟩) x

def geometricMaps (n : ℕ)
    (linear : ∀ {a b : C} f (hf : B.pull f a = b), G.realizes (G.matrixMap f) (U.pull f hf)) :
    G.CohomologyMaps (G.bundleTranslations (n • R.bundle)) where
  pull := G.projective
  linear := linear
  theta t := G.realizes_lift t t.eq

end ProductModel
end
end ACSP.Arithmetic.Dihedral
