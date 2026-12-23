import ACSP.DihedralTorsionModule

/-! # The matrix action on the scheme restricts to the computed theta labels -/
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
open scoped Matrix.Module
variable [Module O (Additive (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.E))]

def coordinates (z : pt ⟶ G.X) : (J) → Additive (pt ⟶ G.E) :=
  fun i => .ofMul (z ≫ G.p i)

omit [Module O (Additive (pt ⟶ G.E))] in
theorem coordinates_inj : Function.Injective G.coordinates := by
  intro x y h
  apply Fan.IsLimit.hom_ext G.prod
  intro i
  exact Additive.ofMul.injective (congrFun h i)

theorem coordinates_labels (x : (J) → G.torsionSubmodule n) :
    G.coordinates ((G.ellipticTorsion n).labels (.ofAdd x)) = fun i => (x i).val := by
  funext i
  exact congrArg Additive.ofMul (G.actual_coordinate x i)

variable {T : Type} [Group T] (H : G.Translations (n • R.bundle) T)

structure PointAction (H : G.Translations (n • R.bundle) T) where
  pull : ProjectivePull (k := k) G.X U.space
  act : Matrix (Fin 3 ⊕ Fin m) (Fin 3 ⊕ Fin m) O → (G.X ⟶ G.X)
  [mon : ∀ f, IsMonHom (act f)]
  action : ∀ f z, G.coordinates (z ≫ act f) = f • G.coordinates z
  linear : ∀ {a b : C} f (hf : B.pull f a = b), pull.over (act f) (U.pull f hf)
  theta : ∀ c, pull.over (rightTranslate (H.ext.q c)) (H.op c).toLinearMap

namespace PointAction
attribute [instance] mon
variable {G H} (M : G.PointAction H)

def matrix (M : G.PointAction H) : G.MatrixGeometry (G.ellipticTorsion n) H where
  pull := M.pull
  act := M.act
  torsion f x := by
    apply G.coordinates_inj
    rw [M.action,G.coordinates_labels,G.coordinates_labels,G.restrict_matrix]
  linear := M.linear
  theta := M.theta

end PointAction
end ProductModel
end
end ACSP.Arithmetic.Dihedral
