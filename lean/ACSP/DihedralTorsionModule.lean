import ACSP.DihedralGeometricTorsion
import ACSP.DihedralMatrixGeometry

/-! # The torsion module inside the group of geometric points -/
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

def torsionSubmodule (n : ℕ) : Submodule O (Additive (pt ⟶ G.E)) :=
  LinearMap.ker (n • (LinearMap.id : Module.End O (Additive (pt ⟶ G.E))))

def ellipticTorsion (n : ℕ) : G.Torsion n (G.torsionSubmodule n) where
  point := {
    toFun y := y.toAdd.val.toMul
    map_one' := rfl
    map_mul' _ _ := rfl }
  injective := fun _ _ h => Multiplicative.toAdd.injective
    (Subtype.ext (Additive.toMul.injective h))
  image z := by
    constructor
    · intro h
      refine ⟨.ofAdd ⟨.ofMul z,?_⟩,rfl⟩
      change n • Additive.ofMul z = 0
      rw [← ofMul_pow,h,ofMul_one]
    rintro ⟨y,rfl⟩
    have kill : n • y.toAdd.val = 0 := y.toAdd.property
    exact congrArg Additive.toMul kill

theorem actual_coordinate (x : (J) → G.torsionSubmodule n) (i : J) :
    (G.ellipticTorsion n).labels (.ofAdd x) ≫ G.p i = (x i).val.toMul :=
  (G.ellipticTorsion n).coord _ i

theorem restrict_matrix (f : Matrix (J) (J) O) (x : (J) → G.torsionSubmodule n) :
    (f • (fun i => (x i).val)) = fun i => ((f • x) i).val := by
  funext i
  simp only [Matrix.Module.smul_apply,Submodule.coe_sum,Submodule.coe_smul_of_tower]

end ProductModel
end
end ACSP.Arithmetic.Dihedral
