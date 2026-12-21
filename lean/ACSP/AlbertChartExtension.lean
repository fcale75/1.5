import ACSP.AlbertChartAction
import ACSP.AlbertDiagonal

/-! # Compatibility of the affine charts and their symmetries with extension of scalars -/
namespace ACSP.Cayley.Composition.Extension
open Module Matrix Double Double.Entries
noncomputable section

variable {F V K O : Type} [Field F] [NonAssocRing V] [Module F V] [StarRing V]
    [Field K] [NonAssocRing O] [Module K O] [StarRing O]
    {M : Composition F V} {N : Composition K O} {σ : F →+* K} (e : Extension M N σ)
    {d : Fˣ} {b : Kˣ} (S : ScalarStar F V) (T : ScalarStar K O)
    (u : σ (d:F) = (b:K))
local notation "J" => space (weights d) S
local notation "L" => space (weights b) T
local notation "E" => e.mapSpace S T u
variable [CharZero F] [CharZero K] [Nontrivial V] [Nontrivial O]
    [IsScalarTower F V V] [SMulCommClass F V V] [IsScalarTower K O O] [SMulCommClass K O O]
    [FiniteDimensional F V] (dim : finrank F V = finrank K O) (nd : M.Nondegenerate)
local notation "G" => automorphisms (weights d) S
local notation "H" => automorphisms (weights b) T


open Coordinates
def column (x : Fin 3 → V) := fun j => e.ι (x j)

omit [CharZero F] [Nontrivial V] [FiniteDimensional F V]
    [IsScalarTower F V V] [SMulCommClass F V V] [IsScalarTower K O O] [SMulCommClass K O O] in
theorem column_real (i : Fin 3) (x : Fin 3 → V) :
    e.column (realAt M i x) = realAt N i (e.column x) := by
  funext j
  by_cases h : j = i <;> simp [column,realAt,h,map_smulₛₗ,e.real,e.one]

include u in
omit [CharZero F] [CharZero K] [Nontrivial V] [FiniteDimensional F V]
    [IsScalarTower F V V] [SMulCommClass F V V] [IsScalarTower K O O] [SMulCommClass K O O] in
theorem length_map (x : Fin 3 → V) :
    σ (columnLength M (weights d) x) = columnLength N (weights b) (e.column x) := by
  simp only [columnLength,map_sum,map_mul,weight u,e.norm,column]

def columnPoint (M : Composition F V) (d : Fˣ) (S : ScalarStar F V) (x : Fin 3 → V) :
    space (weights d) S := ⟨projector M _ x,projector_hermitian M x⟩

omit [CharZero F] [CharZero K] [Nontrivial V] [FiniteDimensional F V]
    [IsScalarTower F V V] [SMulCommClass F V V] [IsScalarTower K O O] [SMulCommClass K O O] in
theorem column_map (x : Fin 3 → V) :
    E (columnPoint M d S x) = columnPoint N b T (e.column x) := by
  apply Subtype.ext
  refine Matrix.ext fun j k => ?_
  rw [entry]
  simp only [columnPoint,projector,Matrix.of_apply,map_smulₛₗ,map_div₀,weight u,
    e.length_map u,e.mul,e.conj,column]

set_option maxHeartbeats 800000 in
include dim nd u in
theorem chart_map (x : Fin 3 → V) {g : G}
    (eq : ∀ y : J, (g.val y).val = symmetry (projector M (weights d) x) y.val) (z : L) :
    ((e.automorphism S T u dim nd g).val z).val =
      symmetry (projector N (weights b) (e.column x)) z.val := by
  have l : (e.automorphism S T u dim nd g).val.toLinearMap =
      signMap (columnPoint N b T (e.column x)) := by
    refine e.matrix_ext S T u dim nd fun y => ?_
    change (e.automorphism S T u dim nd g).val (E y) = signAction (columnPoint N b T (e.column x)) (E y)
    have act : g.val y = signAction (columnPoint M d S x) y :=
      Subtype.ext ((eq y).trans (signAction_val (columnPoint M d S x) y).symm)
    rw [automorphism_apply,act,map_sign,column_map]
  exact (congrArg Subtype.val (LinearMap.congr_fun l z)).trans (signAction_val (columnPoint N b T (e.column x)) z)

end
end ACSP.Cayley.Composition.Extension
