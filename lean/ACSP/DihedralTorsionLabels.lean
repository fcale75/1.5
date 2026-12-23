import ACSP.DihedralGeometricStabilizer
import ACSP.DihedralProductModel

/-! # From labels for elliptic torsion to the translation stabilizer -/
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

structure Torsion (G : ProductModel R U d) (n : ℕ) (Y : Type) [AddCommGroup Y] where
  point : Multiplicative Y →* (pt ⟶ G.E)
  injective : Function.Injective point
  image : ∀ z, z^n = 1 ↔ ∃ y, point y = z

namespace Torsion
variable {G} (e : G.Torsion n Y)

include e in
theorem killed (y : Y) : n • y = 0 := by
  have h := (e.image _).mpr ⟨Multiplicative.ofAdd y,rfl⟩
  rw [← map_pow,← map_one e.point] at h
  exact congrArg Multiplicative.toAdd (e.injective h)

def labels : Multiplicative ((J) → Y) →* (pt ⟶ G.X) where
  toFun x := Fan.IsLimit.lift G.prod (fun i => e.point (.ofAdd (x.toAdd i)))
  map_one' := by
    apply Fan.IsLimit.hom_ext G.prod
    intro i
    refine (Fan.IsLimit.fac G.prod _ i).trans ?_
    change e.point 1 = (1 : pt ⟶ G.X) ≫ G.p i
    rw [map_one,one_comp]
  map_mul' x y := by
    apply Fan.IsLimit.hom_ext G.prod
    intro i
    change _ ≫ G.p i = _ ≫ G.p i
    have fac (w : (J) → (pt ⟶ G.E)) : Fan.IsLimit.lift G.prod w ≫ G.p i = w i :=
      Fan.IsLimit.fac G.prod w i
    rw [mul_comp,fac,fac,fac,← map_mul]
    rfl

theorem coord (x : Multiplicative ((J) → Y)) (i : J) :
    e.labels x ≫ G.p i = e.point (.ofAdd (x.toAdd i)) :=
  Fan.IsLimit.fac G.prod _ i

theorem inj : Function.Injective e.labels := by
  intro x y eq
  apply Multiplicative.toAdd.injective
  funext i
  apply Multiplicative.ofAdd.injective
  apply e.injective
  rw [← e.coord,← e.coord,eq]

theorem image_labels [IsAlgClosed k] (law : AbelianLaws d) (z : pt ⟶ G.X) :
    G.Q.pullClass G.Q (rightTranslate z).left (n • R.bundle) = n • R.bundle ↔
      ∃ x, e.labels x = z := by
  rw [G.bundle,translation_iff G.p G.prod G.P G.Q G.S G.sep G.t law G.principal]
  constructor
  · intro h
    choose x hx using fun i => (e.image _).mp (h i)
    refine ⟨.ofAdd (fun i => (x i).toAdd),Fan.IsLimit.hom_ext G.prod _ _ ?_⟩
    intro i
    exact (e.coord _ i).trans (hx i)
  rintro ⟨x,rfl⟩ i
  exact (e.image _).mpr ⟨_,(e.coord x i).symm⟩

end Torsion
end ProductModel
end
end ACSP.Arithmetic.Dihedral
