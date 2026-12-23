import ShearEuler
import ACSP.NormalizedPolarSquare

/-! # Pulling back the normalized Poincaré bundle on the square -/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem Euler
noncomputable section
set_option maxHeartbeats 2600000
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X] [IsCommMonObj X]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (P : PicardSystem X.left A) (Q : PicardSystem (X ⊗ X).left B) (S : PicardProducts X)
local notation "x" => (CartesianMonoidalCategory.fst X X : X ⊗ X ⟶ X)
local notation "y" => (CartesianMonoidalCategory.snd X X : X ⊗ X ⟶ X)
attribute [local instance] PicardProducts.c PicardProducts.a

local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "r" => (prod.fst : X ⨯ X ⟶ X)
local notation "s" => (prod.snd : X ⨯ X ⟶ X)
variable {P S} (D : DualVariety P S)

def secondMap (g : X ⟶ X) : X ⊗ X ⟶ X ⊗ X :=
  CartesianMonoidalCategory.lift x (y ≫ g)

include D in
theorem cross_pull (h a : A) (g : X ⟶ X) [IsMonHom g]
    (fac : g ≫ D.polar h = D.polar a) :
    Q.pullClass Q (secondMap g).left (crossClass P Q h) = crossClass P Q a := by
  let U := S.double
  have eq : mixed U g P h - P.pullClass U (s ≫ g).left h =
      mixed U (𝟙 X) P a - P.pullClass U (s).left a := by
    apply sub_eq_zero.mp
    apply S.universal.seesaw P U
    · intro z
      change U.pullClass P (row X z).left _ = 0
      rw [map_sub,map_sub,map_sub,mixed_row,mixed_row,Category.comp_id,
        ← P.pull_comp U P,← P.pull_comp U P,← Over.comp_left,← Over.comp_left,
        ← D.polar_eval,← D.polar_eval,Category.assoc,fac]
      rw [row,← Category.assoc (prod.lift _ _) (s) g,prod.lift_snd,
        Category.assoc,P.constant,P.constant,sub_self]
    · change U.pullClass P (column X (1 : pt ⟶ X)).left _ = 0
      rw [map_sub,map_sub,map_sub,mixed_column,mixed_column,
        ← P.pull_comp U P,← P.pull_comp U P,← Over.comp_left,← Over.comp_left,
        translate_one,Over.id_left,P.pull_id,P.pull_id,P.pull_id]
      simp only [column,← Category.assoc,prod.lift_snd,Category.id_comp,Over.id_left,P.pull_id,sub_self]
  have t := congrArg (U.pullClass Q (prod.lift x y).left) eq
  simp only [mixed,Category.comp_id,map_sub,← P.pull_comp U Q,← Over.comp_left,
    comp_mul,← Category.assoc,prod.lift_fst,prod.lift_snd] at t
  simp only [crossClass,map_sub,← P.pull_comp Q Q,← Over.comp_left,secondMap,comp_mul,
    CartesianMonoidalCategory.lift_fst,CartesianMonoidalCategory.lift_snd]
  exact t

end
end ACSP.Polarization.Snapper
