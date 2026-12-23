import ACSP.DihedralSchemeMatrix

/-! # It suffices to specify the endomorphisms on the one elliptic curve -/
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

structure CurveAction where
  endo : O → (G.E ⟶ G.E)
  [mon : ∀ b, IsMonHom (endo b)]
  realize : ∀ i b, (G.row (Pi.single i b)).toMul = G.p i ≫ endo b
  points : ∀ b (z : pt ⟶ G.E), Additive.ofMul (z ≫ endo b) = b • Additive.ofMul z

namespace CurveAction
attribute [instance] mon
variable {G} (L : G.CurveAction)
include L

theorem single : G.singleAction := by
  intro i b x
  rw [L.realize,← Category.assoc,L.points]
  rfl

theorem hom_row (v : (J) → O) : IsMonHom (G.row v).toMul := by
  suffices h : ∀ s : Finset (J), IsMonHom (G.row (∑ i ∈ s, Pi.single i (v i))).toMul by
    simpa only [Finset.univ_sum_single] using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,map_zero,toMul_zero,CategoryTheory.Hom.one_def]
    infer_instance
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,map_add,toMul_add,L.realize,CategoryTheory.Hom.mul_def]
    infer_instance

theorem matrix_one [IsAlgClosed k] :
    G.matrixMap (1 : Matrix (J) (J) O) = 𝟙 G.X := by
  apply proper_ext
  intro x
  apply G.coordinates_inj
  rw [G.matrix_value L.single,one_smul,Category.comp_id]

theorem matrix_mul [IsAlgClosed k] (f g : Matrix (J) (J) O) :
    G.matrixMap (f*g) = G.matrixMap g ≫ G.matrixMap f := by
  apply proper_ext
  intro x
  apply G.coordinates_inj
  rw [← Category.assoc,G.matrix_value L.single,G.matrix_value L.single,
    G.matrix_value L.single,mul_smul]

end CurveAction
end ProductModel
end
end ACSP.Arithmetic.Dihedral
