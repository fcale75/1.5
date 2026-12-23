import ACSP.DepthRealize
import ACSP.HurwitzTowerCriterion

/-! # Matching the first level using integral matrices

The two kernels on integral matrices are the cubic determinant
kernel away from the prime and the linear reduction kernel there.
The intersection maps bijectively to the first arithmetic level.
-/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion Words LevelSpace FiniteModel Sp Sp.Parameter.Depth CentralRestriction
noncomputable section
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous Sp.symplectic_topology
variable {S G : Type} [Group S] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {δ : S →* G} {U : OpenSubgroup G}
    {P : Type} [NontriviallyNormedField P] {O : Subring P}
    {F J : Type} [Field F] [Fintype F] [Group J] {N : Subgroup H}
    {R : Reduction N J} {C : CentralQuotient F J}
    {L : LinearLift R C} {π : Pˣ} {mem : π.val ∈ O} {D : Tower δ U (Fin 3) O}
local notation "Γ₀" => D.gamma mem 1

structure FirstReduction (L : LinearLift R C) (D : Tower δ U (Fin 3) O)
    (mem : π.val ∈ O) where
  φ : Linear →* S
  level : L.level ≃* D.gamma mem 1
  value : ∀ y, (level y).val = φ y.val
  away : ∀ a, cubic (L.q a) = 1 → δ (φ a) ∈ D.B
  local_one : ∀ a, L.r a = 1 → Principal O (π.val^1) (D.place.proj (δ (φ a)))

namespace FirstReduction
variable (M : FirstReduction L D mem)

def words : (Γ₀) ≃* N := M.level.symm.trans L.levelEquiv

omit [IsTopologicalGroup G] in
theorem words_apply (y : L.level) : M.words (M.level y) = L.toLevel y := by
  rw [words,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]
  rfl

omit [IsTopologicalGroup G] in
theorem value_conj (a : Linear) (y : L.level) :
    (M.level (conjugate L.level a⁻¹ y)).val =
      (M.φ a)⁻¹ * (M.level y).val * M.φ a := by
  rw [M.value,M.value]
  change M.φ (a⁻¹ * y.val * a⁻¹⁻¹) = _
  rw [inv_inv,map_mul,map_mul,map_inv]

omit [IsTopologicalGroup G] in
theorem preserves (a : Linear) (y : Γ₀) : (M.φ a)⁻¹ * y.val * M.φ a ∈ (Γ₀) := by
  obtain ⟨x,rfl⟩ := M.level.surjective y
  rw [← M.value_conj]
  exact Subtype.property _

omit [IsTopologicalGroup G] in
theorem equivariant [N.Normal] (a : Linear) (y : Γ₀) :
    M.words ⟨_,M.preserves a y⟩ = conjugate N (L.q a)⁻¹ (M.words y) := by
  obtain ⟨x,rfl⟩ := M.level.surjective y
  have e : (⟨_,M.preserves a (M.level x)⟩ : Γ₀) =
      M.level (conjugate L.level a⁻¹ x) := Subtype.ext (M.value_conj a x).symm
  rw [e,M.words_apply,M.words_apply,L.conjugation,map_inv]

end FirstReduction
end
end ACSP.Hurwitz.Arithmetic
