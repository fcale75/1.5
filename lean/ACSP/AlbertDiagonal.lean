import ACSP.AlbertBaseChange
import ACSP.AlbertReflection

/-! # The reflection and orbit after extension of scalars -/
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

theorem reflection_map :
    e.automorphism S T u dim nd (reflection d S) = reflection b T := by
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply e.matrix_ext S T u dim nd
  intro x
  change (e.automorphism S T u dim nd (reflection d S)).val (E x) =
    signAction (origin b T) (E x)
  rw [automorphism_apply]
  change E (signAction (origin d S) x) = _
  rw [map_sign,origin_map]

theorem orbit_map (g : G) :
    moved (e.automorphism S T u dim nd g) = E (moved g) := by
  change (e.automorphism S T u dim nd g).val (origin b T) = _
  rw [← e.origin_map S T u,automorphism_apply]
  rfl

include dim nd u in
theorem diagonal_moved {A : Type} [Group A] (ρ : G →* A) (π : A →* H)
    (localize : π.comp ρ = e.automorphism S T u dim nd) (g : G) (i j : Fin 3) :
    (moved (π (ρ g))).val i j = e.ι ((moved g).val i j) := by
  rw [← MonoidHom.comp_apply,localize,orbit_map,entry]

include dim nd u in
theorem diagonal_axis {A : Type} [Group A] (ρ : G →* A) (π : A →* H)
    (localize : π.comp ρ = e.automorphism S T u dim nd) :
    IsAxis (π (ρ (reflection d S))) := by
  rw [← MonoidHom.comp_apply,localize,reflection_map]
  exact reflection_axis b T

end
end ACSP.Cayley.Composition.Extension
namespace ACSP.Cayley.Double.Coordinates
open Hermitian Module

theorem dimension {K D O : Type} [Field K] [Ring D] [StarRing D] [Algebra K D]
    [FiniteDimensional K D] [NonAssocRing O] [Module K O] [StarRing O]
    (B : QuaternionModel K D) (C : Coordinates K D O) : finrank K O = 8 := by
  rw [C.pair.finrank_eq,finrank_prod,B.equiv.toLinearEquiv.finrank_eq,QuaternionAlgebra.finrank_eq_four]

end ACSP.Cayley.Double.Coordinates
