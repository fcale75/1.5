import ACSP.DihedralPointAction

/-! # Matrices as homomorphisms of the geometric product -/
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
open MonoidalCategory CartesianMonoidalCategory

def matrixMap (f : Matrix (J) (J) O) : G.X ⟶ G.X :=
  Fan.IsLimit.lift G.prod (fun i => (G.row (f i)).toMul)

omit [Module O (Additive (pt ⟶ G.E))] in
theorem matrix_coords (f : Matrix (J) (J) O) (i : J) :
    G.matrixMap f ≫ G.p i = (G.row (f i)).toMul :=
  Fan.IsLimit.fac G.prod _ i

omit [Module O (Additive (pt ⟶ G.E))] in
theorem matrix_hom (rows : ∀ a, IsMonHom (G.row a).toMul) (f : Matrix (J) (J) O) :
    IsMonHom (G.matrixMap f) := by
  have := rows
  constructor
  · rw [one_eq_one]
    apply Fan.IsLimit.hom_ext G.prod
    intro i
    change (_ ≫ G.matrixMap f) ≫ G.p i = _ ≫ G.p i
    rw [Category.assoc,G.matrix_coords,one_comp,one_comp]
  rw [mul_eq_mul,comp_mul]
  apply Fan.IsLimit.hom_ext G.prod
  intro i
  change (_ ≫ G.matrixMap f) ≫ G.p i = _ ≫ G.p i
  rw [Category.assoc,G.matrix_coords,mul_comp,mul_comp]
  simp [Category.assoc,G.matrix_coords]

def singleAction : Prop :=
  ∀ (i : J) (b : O) (x : pt ⟶ G.X),
    Additive.ofMul (x ≫ (G.row (Pi.single i b)).toMul) = b • G.coordinates x i

theorem row_value (h : G.singleAction) (v : (J) → O) (x : pt ⟶ G.X) :
    Additive.ofMul (x ≫ (G.row v).toMul) = ∑ i, v i • G.coordinates x i := by
  let e : ((J) → O) →+ Additive (pt ⟶ G.E) :=
    AddMonoidHom.mk' (fun w => .ofMul (x ≫ (G.row w).toMul)) (by
      intro a b
      rw [map_add,toMul_add,comp_mul,ofMul_mul])
  change e v = _
  calc
    _ = e (∑ i, Pi.single i (v i)) := by rw [Finset.univ_sum_single]
    _ = _ := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => h i (v i) x

theorem matrix_value (h : G.singleAction) (f : Matrix (J) (J) O) (x : pt ⟶ G.X) :
    G.coordinates (x ≫ G.matrixMap f) = f • G.coordinates x := by
  funext i
  rw [Matrix.Module.smul_apply,← G.row_value h (f i)]
  change Additive.ofMul ((x ≫ G.matrixMap f) ≫ G.p i) = _
  rw [Category.assoc,G.matrix_coords]

end ProductModel
end
end ACSP.Arithmetic.Dihedral
