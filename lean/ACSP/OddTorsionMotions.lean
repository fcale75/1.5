import ACSP.ThetaBundleExtension
import ACSP.OddCohomologyTheta

/-! # Translation by the points killed by the square of the level -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section
variable {k G : Type} [Field k] [AddCommGroup G]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (j : OddIndex)
set_option maxHeartbeats 800000

def killedBySquare (G : Type) [AddCommGroup G] (j : OddIndex) : AddSubgroup G where
  carrier := {x | j.n^2 • x = 0}
  zero_mem' := smul_zero _
  add_mem' := fun {x y} hx hy => by
    change j.n^2 • (x+y) = 0
    rw [smul_add,hx,hy,add_zero]
  neg_mem' := fun {x} hx => by
    change j.n^2 • (-x) = 0
    rw [smul_neg,hx,neg_zero]

abbrev PointGroup (G : Type) [AddCommGroup G] (j : OddIndex) :=
  Multiplicative (killedBySquare G j)

def torsionLabel : Additive (PointGroup G j) →+ G where
  toFun x := x.toMul.toAdd.val
  map_zero' := rfl
  map_add' _ _ := rfl

theorem torsionInj : Function.Injective (torsionLabel (G := G) j) := by
  intro x y e
  exact Additive.toMul.injective (Multiplicative.toAdd.injective (Subtype.ext e))

theorem torsionOnto (x : G) (h : j.n^2 • x = 0) :
    ∃ y, torsionLabel j y = x :=
  ⟨.ofMul (.ofAdd ⟨x,h⟩),rfl⟩

def motions : Motions X.hom (PointGroup G j) where
  move x := (rightTranslate (u (.ofAdd x.toAdd.val))).left
  over _ := Over.w _
  one := by
    change (rightTranslate (u 1)).left = _
    rw [map_one,translate_one]
    rfl
  mul x y := by
    change (rightTranslate (u ((.ofAdd x.toAdd.val) * (.ofAdd y.toAdd.val)))).left = _
    rw [map_mul,translate_mul]
    rfl

theorem motion_point {L : X.left.Modules} (g : (motions u j).Pair L) (x : G) :
    u (.ofAdd x) ≫ Over.homMk g.t g.over =
      u (.ofAdd (x + torsionLabel j (.ofMul g.x))) := by
  have e : Over.homMk g.t g.over = rightTranslate (u (.ofAdd g.x.toAdd.val)) := by
    ext1
    exact g.eq
  rw [e,translate_point,← map_mul]
  rfl

end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
