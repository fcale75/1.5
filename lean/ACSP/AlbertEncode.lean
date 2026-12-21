import ACSP.PlaneModels
import ACSP.AlbertDiagonal

/-! # Extending the two parts of a Hermitian matrix -/
namespace ACSP.Cayley.Composition.Subplane
open Matrix Double Module
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] ring
variable {F V K L X : Type} [Field F] [CharZero F] [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V]
    {M : Composition F V} [NontriviallyNormedField K] {σ : F →+* K}
    [Field L] [CharZero L] [NonAssocRing X] [Module L X] [StarRing X]
    [IsScalarTower L X X] [SMulCommClass L X X] [Nontrivial X]
    {N : Composition L X} {τ : F →+* L}
    {f : Extension M N τ} {P : Subplane M σ} (m : Models f P)
    {d : Fˣ} {c : Lˣ} (dc : τ d.val = c.val)
local notation "φ" => Pair.extendMap (toPair P) f

omit [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V]
    [IsScalarTower L X X] [SMulCommClass L X X] in
theorem extend_star (x : P.algebra) : φ (star x) = star (φ x) := by
  ext <;> simp [Pair.extendMap]

omit [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V]
    [IsScalarTower L X X] [SMulCommClass L X X] in
theorem extend_scale (a : F) (x : P.algebra) : φ (a • x) = τ a • φ x := by
  ext <;> simp [Pair.extendMap]

include dc in
omit [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V]
    [IsScalarTower L X X] [SMulCommClass L X X] in
theorem extend_skew (u : Col P.algebra) (i j : Fin 3) :
    φ (skew d.val u i j) = skew c.val (fun r => φ (u r)) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [skew,extend_scale,extend_star,dc]

def extend_parts (f : Extension M N τ) (P : Subplane M σ) (a : Mat P.algebra × Col P.algebra) :
    Mat (P.extended f) × Col (P.extended f) :=
  ((P.toPair.extendMap f).mapMatrix a.1,fun i => P.toPair.extendMap f (a.2 i))

include dc in
omit [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V]
    [IsScalarTower L X X] [SMulCommClass L X X] in
theorem Models.encode (a : Mat P.algebra × Col P.algebra) (i j : Fin 3) :
    f.ι (m.rational.encode d.val a i j) =
      m.localModel.encode c.val (extend_parts f P a) i j := by
  apply m.localModel.pair.injective
  rw [m.pair,Coordinates.encode,Coordinates.encode,Coordinates.join_pair,
    Coordinates.join_pair,extend_skew dc]
  rfl

end
end ACSP.Cayley.Composition.Subplane
