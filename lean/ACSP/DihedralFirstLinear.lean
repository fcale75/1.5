import ACSP.DihedralFirstSquare
import ACSP.SheafEulerDimension
import ACSP.CechChainScalars

/-! # Linear pullback for sheaves of modules in arbitrary characteristic -/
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

def forgetLift (a : L ⟶ (pushforward f).obj M) :
    (additiveSheaf X).obj L ⟶ (push f.base).obj ((additiveSheaf Y).obj M) :=
  (additiveSheaf X).map a

theorem respect (hf : f ≫ p = q) (a : L ⟶ (pushforward f).obj M) (c : k) :
    (additiveSheaf X).map (scalarMap p L c) ≫ forgetLift a =
      forgetLift a ≫ (push f.base).map ((additiveSheaf Y).map (scalarMap q M c)) := by
  have e := congrArg (fun b => (additiveSheaf X).map b) (BundleChain.scalar_over hf a c)
  simp only [Functor.map_comp] at e
  exact e

def linear (hf : f ≫ p = q) (a : L ⟶ (pushforward f).obj M) :
    sheafGroup p L 1 →ₗ[k] sheafGroup q M 1 where
  toFun := pull f.base (forgetLift a)
  map_add' x y := map_add (pull f.base (forgetLift a)) x y
  map_smul' c x := pull_square _ _ _ _ (respect hf a c) x

theorem linear_id (x : sheafGroup p L 1) :
    linear (Category.id_comp p) ((pushforwardId X).inv.app L) x = x :=
  pull_id (show first ((additiveSheaf X).obj L) from x)

theorem linear_vertical (c : k) (x : sheafGroup p L 1) :
    linear (Category.id_comp p) (scalarMap p L c ≫ (pushforwardId X).inv.app L) x = c • x :=
  pull_vertical ((additiveSheaf X).map (scalarMap p L c)) x

end
end ACSP.Inversion.ProjectivePair.Cech.FirstPull
