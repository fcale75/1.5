import ACSP.ExtendPair

/-! # Compatible rational and local coordinates for every selected algebra -/
namespace ACSP.Cayley.Composition.Subplane
open QuaternionAlgebra
open scoped Quaternion
noncomputable section
variable {F V K L X : Type} [Field F] [CharZero F] [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    {M : Composition F V} [NontriviallyNormedField K] {σ : F →+* K}
    [Field L] [CharZero L] [NonAssocRing X] [Module L X] [StarRing X]
    [IsScalarTower L X X] [SMulCommClass L X X] [Nontrivial X] [FiniteDimensional L X]
    {N : Composition L X} {τ : F →+* L}
    (f : Extension M N τ) (P : Subplane M σ)

abbrev extended := ℍ[L,(P.toPair.extend f).a,(P.toPair.extend f).b]

structure Models (f : Extension M N τ) (P : Subplane M σ) where
  rational : Double.Coordinates F P.algebra V
  localModel : Double.Coordinates L (P.extended f) X
  incl : rational.incl = P.toPair.map
  localIncl : localModel.incl = (P.toPair.extend f).map
  parameter : localModel.c = τ rational.c
  pair : ∀ x, localModel.pair (f.ι x) =
    (P.toPair.extendMap f (rational.pair x).1,P.toPair.extendMap f (rational.pair x).2)

def models (dim : Module.finrank F V = 8) (localDim : Module.finrank L X = 8)
    (nd : M.Nondegenerate) : Models f P := by
  apply Classical.choice
  have ha : P.toPair.a ≠ 0 := neg_ne_zero.mpr P.fst
  have hb : P.toPair.b ≠ 0 := neg_ne_zero.mpr P.snd
  obtain ⟨W,Z,i,j,c,h⟩ := P.toPair.compatible_doubling f dim localDim nd ha hb
  exact ⟨⟨W,Z,i,j,c,h⟩⟩

omit [FiniteDimensional F V] [FiniteDimensional L X] [IsScalarTower F V V]
    [SMulCommClass F V V] [Nontrivial V] [IsScalarTower L X X] [SMulCommClass L X X] in
theorem Models.entry {f : Extension M N τ} {P : Subplane M σ} (m : Models f P)
    (x : P.algebra) : m.localModel.incl (P.toPair.extendMap f x) = f.ι (m.rational.incl x) := by
  rw [m.localIncl,m.incl,P.toPair.extended_entry]

end
end ACSP.Cayley.Composition.Subplane
