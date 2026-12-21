import ACSP.AlbertLocalDensity

/-! # Weak approximation from normal generation by the reflection -/
namespace ACSP.Cayley.Composition.Extension
open Filter Topology Module Matrix Double Double.Entries
noncomputable section

variable {F V K O : Type} [Field F] [NonAssocRing V] [Module F V] [StarRing V]
    [NontriviallyNormedField K] [CompleteSpace K] [NormedEntries O] [NormedSpace K O] [StarRing O]
    {M : Composition F V} {N : Composition K O} {σ : F →+* K} (e : Extension M N σ)
    {d : Fˣ} {b : Kˣ} (S : ScalarStar F V) (T : ScalarStar K O)
    (u : σ (d:F) = (b:K))
local notation "J" => space (weights d) S
local notation "L" => space (weights b) T
local notation "E" => e.mapSpace S T u
variable [CharZero F] [CharZero K] [Nontrivial V] [Nontrivial O]
    [IsScalarTower F V V] [SMulCommClass F V V] [IsScalarTower K O O] [SMulCommClass K O O]
    [FiniteDimensional F V] [FiniteDimensional K O] (dim : finrank F V = finrank K O) (nd : M.Nondegenerate)
local notation "G" => automorphisms (weights d) S
local notation "H" => automorphisms (weights b) T


open scoped LocalAlbert
attribute [local instance] LocalAlbert.group
open Coordinates
variable (eight : finrank F V = 8) (ani : ∀ v : V, v ≠ 0 → M.norm v ≠ 0)
    (dense : DenseRange e.ι)
local notation "ρ" => e.automorphism S T u dim nd

include eight ani dense in
theorem density_of_generator
    (gen : ∀ A : Subgroup H, A.Normal → reflection b T ∈ A → A = ⊤) :
    DenseRange ρ := by
  let R := (ρ).range.topologicalClosure
  have h : reflection b T ∈ R.normalCore :=
    fun g => e.approximate_reflection S T u dim nd eight ani dense g
  have full := gen _ inferInstance h
  intro g
  exact R.normalCore_le (show g ∈ R.normalCore by rw [full]; trivial)

end
end ACSP.Cayley.Composition.Extension

