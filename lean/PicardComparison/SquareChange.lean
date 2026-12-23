import ACSP.PicardCubePowers
import ACSP.SnapperPullFamily
import SquareMonomial

/-! # An integral change of coordinates on the square -/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj
open Additive Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
noncomputable section
set_option maxHeartbeats 2400000

theorem change_diagonal {M A : Type} [CommGroup M] [AddCommGroup A] {c : M → A}
    (h : CubeLaw c) (s : ∀ x, c x⁻¹ = c x) (x y : M) :
    (-6 : ℤ) • c (x*y) + c (x^2*y^3) = (-2 : ℤ) • c x + (3 : ℤ) • c y := by
  have e : CubeLaw.mixed c (x^2) (y^3) = 2 • (3 • CubeLaw.mixed c x y) := by
    rw [h.power_left,CubeLaw.flip x (y^3),h.power_left,CubeLaw.flip y x]
  rw [CubeLaw.mixed,CubeLaw.mixed,h.symmetric_power x (s x),h.symmetric_power y (s y)] at e
  rw [show c (x^2*y^3) =
      (c (x^2*y^3) - (2^2 : ℕ) • c x - (3^2 : ℕ) • c y) + (2^2 : ℕ) • c x + (3^2 : ℕ) • c y by abel,e]
  norm_num
  abel

variable {k : Type} [Field k] (X : Over (Spec (CommRingCat.of k))) [GrpObj X] [IsCommMonObj X]
local notation "x" => (CartesianMonoidalCategory.fst X X : X ⊗ X ⟶ X)
local notation "y" => (CartesianMonoidalCategory.snd X X : X ⊗ X ⟶ X)

def squareChange : X ⊗ X ≅ X ⊗ X where
  hom := CartesianMonoidalCategory.lift (x*y) (x^2*y^3)
  inv := CartesianMonoidalCategory.lift (x^3*y⁻¹) ((x^2)⁻¹*y)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [Category.assoc,CartesianMonoidalCategory.lift_fst,CartesianMonoidalCategory.lift_snd,Category.id_comp,comp_mul,
        comp_pow,GrpObj.comp_inv] <;> apply Additive.ofMul.injective <;>
      simp only [ofMul_mul,ofMul_inv,ofMul_pow] <;> abel
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [Category.assoc,CartesianMonoidalCategory.lift_fst,CartesianMonoidalCategory.lift_snd,Category.id_comp,comp_mul,
        comp_pow] <;> apply Additive.ofMul.injective <;>
      simp only [ofMul_mul,ofMul_inv,ofMul_pow] <;> abel

variable {X} [CharP k 2] [IsAlgClosed k] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left] {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (P : PicardSystem X.left A) (Q : PicardSystem (X ⊗ X).left B) (S : PicardProducts X)
attribute [local instance] PicardProducts.c PicardProducts.a

include S in
theorem squareChange_pull (a : A) (sym : P.pullClass P (inverseMap X) a = a) :
    Q.pullClass Q (squareChange X).hom.left
      ((-6 : ℤ) • P.pullClass Q (x).left a + P.pullClass Q (y).left a) =
      (-2 : ℤ) • P.pullClass Q (x).left a + (3 : ℤ) • P.pullClass Q (y).left a := by
  let c := fun f : X ⊗ X ⟶ X => P.pullClass Q f.left a
  have cube : CubeLaw c :=
    ⟨P.at_one Q a,P.cube_law Q S.double S.triple
      (S.universal.faces P S.double S.triple) a⟩
  have s : ∀ f, c f⁻¹ = c f := by
    intro f
    have h := congrArg (P.pullClass Q f.left) sym
    rw [← P.pull_comp P Q,inverseMap,← Over.comp_left,GrpObj.comp_inv,Category.comp_id] at h
    exact h
  rw [map_add,map_zsmul,← P.pull_comp Q Q,← P.pull_comp Q Q,← Over.comp_left,
    ← Over.comp_left,squareChange]
  simp only [CartesianMonoidalCategory.lift_fst,CartesianMonoidalCategory.lift_snd]
  exact change_diagonal cube s x y

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.squareChange_pull
