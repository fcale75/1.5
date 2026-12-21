import ACSP.PicardCoordinateFaces

/-! # Translates and pullback values from the three faces

The maps into the Picard group, including the difference between a
translate and the original class, are derived from the same system of
representatives. -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap OddCohomology
noncomputable section
variable {k G A B D : Type} [Field k] [AddCommGroup G] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup D] {X Y Z : Over (Spec (CommRingCat.of k))} [GrpObj X]
set_option maxHeartbeats 1800000
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
variable (P : PicardSystem X.left A) (Q : PicardSystem Y.left B) (R : PicardSystem Z.left D)
variable (S : PicardSystem (X ⨯ X).left B) (T : PicardSystem (X ⨯ X ⨯ X).left D)
    (cube : faces S T) (u : Multiplicative G ≃* (pt ⟶ X))

def values (cube : faces S T) (a : A) : PicardValues (X := X) (P.rep a) A where
  value f := P.pullClass P f.left a
  same f g eq := by
    have e : P.pullClass P f.left a = P.pullClass P g.left a := eq
    obtain ⟨i⟩ := (P.pull_iff P _ _ _).mp e
    exact ⟨i ≪≫ (P.comparison P g.left a).symm⟩
  constant x := P.constant P x a
  cube := P.cube_law P S T cube a

theorem pullbacks (cube : faces S T) (a : A) (f : X ⟶ X) :
    Nonempty ((Scheme.Modules.pullback f.left).obj (P.rep a) ≅ P.rep ((P.values S T cube a).value f)) :=
  ⟨P.comparison P f.left a⟩

include cube in
theorem translates_add (a : A) (x y : pt ⟶ X) :
    P.pullClass P (rightTranslate (x*y)).left a - a =
      (P.pullClass P (rightTranslate x).left a - a) +
      (P.pullClass P (rightTranslate y).left a - a) := by
  have e := P.cube_law P S T cube a (𝟙 X) (toBase X ≫ x) (toBase X ≫ y)
  have id : P.pullClass P (Over.Hom.left (𝟙 X)) a = a := P.pull_id a
  rw [P.constant P x,P.constant P y,id,← comp_mul,P.constant P] at e
  rw [rightTranslate,comp_mul,← _root_.mul_assoc,e,rightTranslate,rightTranslate]
  abel

def difference (cube : faces S T) (u : Multiplicative G ≃* (pt ⟶ X)) (a : A) : G →+ A :=
  AddMonoidHom.mk' (fun x => P.pullClass P (rightTranslate (u (.ofAdd x))).left a - a)
    (fun x y => by
      rw [ofAdd_add,map_mul]
      exact P.translates_add S T cube a _ _)

theorem representatives (cube : faces S T) (u : Multiplicative G ≃* (pt ⟶ X)) :
    PicardRepresentatives u P.rep (P.pullClass P (inverseMap X)) (P.difference S T cube u) where
  line := P.line
  faithful := P.faithful
  add := P.add
  inverse a := ⟨P.comparison P _ a⟩
  translate a x := by
    apply (P.pull_iff P _ _ _).mp
    change P.pullClass P _ a = a + (P.pullClass P (rightTranslate (u (.ofAdd x))).left a - a)
    abel

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
