import ACSP.DihedralFirstComposition
import Mathlib.Algebra.Module.Shrink

/-! # Small vector spaces for first cohomology

Every class is the boundary of a section of the cokernel of an
injective embedding. Smallness needs no finiteness theorem.
-/
namespace ACSP.Inversion.ProjectivePair.Cech.FirstPull
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Scheme.Modules
noncomputable section
set_option maxHeartbeats 2000000
attribute [local instance] extFirst
variable {k : Type} [Field k] {X Y Z : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {r : Z ⟶ Spec (CommRingCat.of k)}
    {L : X.Modules} {M : Y.Modules} {N : Z.Modules}
    {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}

scoped instance firstSmall (p : X ⟶ Spec (CommRingCat.of k)) (L : X.Modules) :
    Small.{0} (sheafGroup p L 1) :=
  small_of_surjective (onto ((additiveSheaf X).obj L))

abbrev space (p : X ⟶ Spec (CommRingCat.of k)) (L : X.Modules) :=
  Shrink.{0} (sheafGroup p L 1)

def identify (p : X ⟶ Spec (CommRingCat.of k)) (L : X.Modules) :
    space p L ≃ₗ[k] sheafGroup p L 1 :=
  Shrink.linearEquiv.{0} k _

def induced (hf : f ≫ p = q) (a : L ⟶ (pushforward f).obj M) :
    space p L →ₗ[k] space q M :=
  (identify q M).symm.toLinearMap.comp ((linear hf a).comp (identify p L).toLinearMap)

theorem induced_apply (hf : f ≫ p = q) (a : L ⟶ (pushforward f).obj M) (x : space p L) :
    identify q M (induced hf a x) = linear hf a (identify p L x) :=
  (identify q M).apply_symm_apply _

theorem induced_id (x : space p L) :
    induced (Category.id_comp p) ((pushforwardId X).inv.app L) x = x := by
  apply (identify p L).injective
  rw [induced_apply,linear_id]
  rfl

theorem induced_comp (hf : f ≫ p = q) (hg : g ≫ q = r) (hh : h ≫ p = r)
    (e : g ≫ f = h) (a : L ⟶ (pushforward f).obj M) (b : M ⟶ (pushforward g).obj N)
    (x : space p L) :
    induced hh (BundleChain.chain e a b) x = induced hg b (induced hf a x) := by
  apply (identify r N).injective
  rw [induced_apply,induced_apply,induced_apply,linear_chain hf hg]

end
end ACSP.Inversion.ProjectivePair.Cech.FirstPull
