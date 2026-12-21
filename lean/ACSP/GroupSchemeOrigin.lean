import ACSP.SummandPointGroup
import ACSP.TensorSquareOrigin

/-! # The origin and inversion on the complementary group scheme -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory MonObj
open scoped Classical
noncomputable section
variable {k : Type} [Field k] {X Z : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Z]
local notation "S" => Spec (CommRingCat.of k)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

def inverseMap (X : Over (Spec (CommRingCat.of k))) [GrpObj X] : X.left ⟶ X.left :=
  ((𝟙 X)⁻¹).left

def identityPoint (X : Over (Spec (CommRingCat.of k))) [GrpObj X] : S ⟶ X.left :=
  (1 : pt ⟶ X).left

theorem inverseMap_over (X : Over (Spec (CommRingCat.of k))) [GrpObj X] :
    inverseMap X ≫ X.hom = X.hom := Over.w _

theorem identityPoint_over (X : Over (Spec (CommRingCat.of k))) [GrpObj X] :
    identityPoint X ≫ X.hom = 𝟙 S := Over.w (1 : pt ⟶ X)

theorem inverseMap_twice (X : Over (Spec (CommRingCat.of k))) [GrpObj X] :
    inverseMap X ≫ inverseMap X = 𝟙 X.left := by
  have h : (𝟙 X)⁻¹ ≫ (𝟙 X)⁻¹ = 𝟙 X := by
    rw [GrpObj.comp_inv,Category.comp_id,inv_inv]
  exact congrArg (fun x : X ⟶ X => x.left) h

theorem identityPoint_fixed (X : Over (Spec (CommRingCat.of k))) [GrpObj X] :
    identityPoint X ≫ inverseMap X = identityPoint X := by
  have h : (1 : pt ⟶ X) ≫ (𝟙 X)⁻¹ = 1 := by
    rw [GrpObj.comp_inv,Category.comp_id,inv_one]
  exact congrArg (fun x : pt ⟶ X => x.left) h

variable {A : Type} [AddCommGroup A]
    (V : Multiplicative A ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z))
    (j : X ⟶ Z) [IsMonHom j]

def pointInFullGroup (x : S ⟶ X.left) : A :=
  if hx : x ≫ X.hom = 𝟙 S then
    (V.symm ((Over.homMk x hx : pt ⟶ X) ≫ j)).toAdd else 0

theorem pointInFullGroup_zero (r : Z ⟶ X) (split : j ≫ r = 𝟙 X)
    (x : S ⟶ X.left) (hx : x ≫ X.hom = 𝟙 S) (zero : pointInFullGroup V j x = 0) :
    origin (identityPoint X) ∈ Set.range x := by
  let a : pt ⟶ X := Over.homMk x hx
  rw [pointInFullGroup,dite_eq_left hx] at zero
  have eq : a ≫ j = 1 := V.symm.injective ((show V.symm (a ≫ j) = 1 from
    congrArg Multiplicative.ofAdd zero).trans (map_one V.symm).symm)
  have e : a = 1 := by
    have s : a ≫ j = (1 : pt ⟶ X) ≫ j := eq.trans (one_comp j).symm
    simpa only [Category.assoc,split,Category.comp_id] using
      congrArg (fun u : pt ⟶ Z => u ≫ r) s
  have z : x = identityPoint X := congrArg (fun u : pt ⟶ X => u.left) e
  rw [z,range_origin]
  exact Set.mem_singleton _

theorem pointInFullGroup_neg (x : S ⟶ X.left) (hx : x ≫ X.hom = 𝟙 S) :
    pointInFullGroup V j (x ≫ inverseMap X) = -pointInFullGroup V j x := by
  let a : pt ⟶ X := Over.homMk x hx
  have hy : (x ≫ inverseMap X) ≫ X.hom = 𝟙 S := by
    rw [Category.assoc,inverseMap_over,hx]
  rw [pointInFullGroup,pointInFullGroup,dite_eq_left hx,dite_eq_left hy]
  change (V.symm ((a ≫ (𝟙 X)⁻¹) ≫ j)).toAdd = -(V.symm (a ≫ j)).toAdd
  rw [GrpObj.comp_inv,Category.comp_id,GrpObj.inv_comp,map_inv]
  rfl

end
end ACSP.Inversion.ProjectivePair.Cech
