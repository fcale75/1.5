import CoefficientComparison
import ACSP.AffineFrameIso
import ACSP.PicardSystem
import ACSP.LineFrameExpansion
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Bilinear.Sheaves
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.LineBundles

/-! # Identifying the two tensor products

A pairing in the sense of ACSP gives a map from the sheaf tensor
product. It is surjective wherever the second factor is trivial.
A surjection of line bundles is an isomorphism.
-/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open Bilinear.Sheaves Bilinear.Sheaves.SheafBilinearMap Tensor.ProductSheaf
noncomputable section
set_option maxHeartbeats 1900000
variable {X : Scheme.{0}} {M N L : X.Modules}

private theorem injective_of_onto {U : X.Opens} (a : M ⟶ L)
    {x : Γ(M,U)} {y : Γ(L,U)} (hx : TensorFrame.Generator Γ(X,U) x)
    (hy : TensorFrame.Generator Γ(X,U) y) (onto : Function.Surjective (a.app U)) :
    Function.Injective (a.app U) := by
  obtain ⟨z,hz⟩ := onto y
  obtain ⟨r,hr⟩ := hx.2 z
  change r • x = z at hr
  rw [← hr,a.app_smul] at hz
  intro u v he
  obtain ⟨b,rfl⟩ := hx.2 u
  obtain ⟨c,rfl⟩ := hx.2 v
  change a.app U (b • x) = a.app U (c • x) at he
  rw [a.app_smul,a.app_smul] at he
  have e : b = c := hy.1 (show b • y = c • y by
    rw [← hz,smul_comm b r,smul_comm c r,he])
  rw [e]

private theorem iso_of_onto (a : M ⟶ L) (m : locallyFreeOne M) (l : locallyFreeOne L)
    (n : locallyFreeOne N)
    (onto : ∀ {U : X.Opens} (y : Γ(N,U)), FrameOn N U y → Function.Surjective (a.app U)) :
    IsIso a := by
  apply iso_on_frames n
  intro U _ e he
  refine ⟨?_,onto e he⟩
  intro u v eq
  let I := {V : X.Opens // V ≤ U ∧ (∃ x, FrameOn M V x) ∧ ∃ y, FrameOn L V y}
  have cov : U ≤ ⨆ i : I, i.val := by
    intro w hw
    obtain ⟨V,j,⟨_,x,hx⟩,mem⟩ := affine_frame m U w hw
    obtain ⟨W,b,⟨_,y,hy⟩,h⟩ := affine_frame l V w mem
    exact TopologicalSpace.Opens.mem_iSup.mpr
      ⟨⟨W,b.trans j,⟨_,PointFrames.frame_restrict hx b⟩,y,hy⟩,h⟩
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf,M.isSheaf⟩
  apply F.eq_of_locally_eq' (fun i : I => i.val) U (fun i => homOfLE i.property.1) cov _ _
  intro i
  obtain ⟨V,j,⟨x,hx⟩,⟨y,hy⟩⟩ := i
  change res M j u = res M j v
  apply injective_of_onto a (hx V le_rfl) (hy V le_rfl) (onto _ (PointFrames.frame_restrict he j))
  rw [LocalFrameMap.naturality,LocalFrameMap.naturality,eq]

def pairingIso (l : locallyFreeOne L) (m : locallyFreeOne M) (n : locallyFreeOne N)
    (T : TensorPairing M N L) : tensorModule M N ≅ L := by
  let b : SheafBilinearMap M N L :=
    ⟨T.mul,fun h x y => (T.natural (leOfHom h) x y).symm⟩
  let a := (tensorHomEquiv M N L).symm b
  have t : locallyFreeOne (tensorModule M N) :=
    line_of_bundle ((asLineBundle M m).tensor (asLineBundle N n))
  have : IsIso a := by
    apply iso_of_onto a t l n
    intro U y hy v
    obtain ⟨x,hx⟩ := (T.frame y hy).2 v
    let β := tensorHomEquiv M N (tensorModule M N) (𝟙 _)
    have e : β.postcomp a = b := by
      unfold β
      rw [← tensorHomEquiv_postcomp,Category.id_comp]
      exact Equiv.apply_symm_apply _ _
    refine ⟨β.app U x y,?_⟩
    exact (congrArg (fun s : SheafBilinearMap M N L => s.app U x y) e).trans hx
  exact asIso a

def externalIso {Y Z : Scheme.{0}} {A B D : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
    (P : PicardSystem X A) (Q : PicardSystem Y B) (R : PicardSystem Z D)
    (f : Z ⟶ X) (g : Z ⟶ Y) (a : A) (b : B) :
    tensorModule ((Scheme.Modules.pullback f).obj (P.rep a))
      ((Scheme.Modules.pullback g).obj (Q.rep b)) ≅
      R.rep (P.pullClass R f a + Q.pullClass R g b) :=
  tensorModuleCongr (P.comparison R f a) (Q.comparison R g b) ≪≫
    pairingIso (R.line _) (R.line _) (R.line _) (R.product _ _)

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.pairingIso
#print axioms ACSP.Polarization.Snapper.externalIso
