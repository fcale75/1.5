import ACSP.AdelicMatrixLevels

/-! # Comparing the integer and adelic completions of a matrix group -/
namespace ACSP.Arithmetic.Principal
open Matrix Module NumberField IsDedekindDomain HeightOneSpectrum Filter Topology
open scoped Classical NumberField.AdeleRing
noncomputable section
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero FiniteIdeles.proper
variable {Γ F I : Type} [Group Γ] [Field F] [NumberField F] [Fintype I] [DecidableEq I]
local notation "O" => 𝓞 F
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "ι₀" => algebraMap (𝓞 F) F
local notation "J" => (Free.ChooseBasisIndex ℤ (𝓞 F) × I)

variable {U : Type} [Group U] [TopologicalSpace U] {j : Γ →* U} {A : Γ →* Matrix I I F}

namespace MatrixLevels
open Levels
variable (M : MatrixLevels j A)
    (c : Hat Γ →* U) (ct : Continuous c) (agree : ∀ g, c (inclusion Γ g) = j g)

include ct agree in
theorem coordinate (x : Hat Γ) (n : ℕ+) :
    x.val (subgroup M.action n) = 1 ↔ c x ∈ M.level n := by
  apply dense_iff (inclusion_dense Γ) (coordinate_clopen M.action n)
    ((M.level_clopen n).preimage ct) _ x
  intro g
  change (QuotientGroup.mk g : Γ ⧸ (subgroup M.action n).toSubgroup) = 1 ↔
    c (inclusion Γ g) ∈ M.level n
  rw [QuotientGroup.eq_one_iff,agree,M.level_iff]

include ct agree in
theorem kernel_eq : kernel M.action = c.ker := by
  apply Subgroup.ext
  intro x
  change (∀ n, x.val (subgroup M.action n) = 1) ↔ c x = 1
  rw [← M.level_intersection]
  exact forall_congr' fun n => M.coordinate c ct agree x n

include ct agree in
theorem completion [T2Space U] (dense : DenseRange j) :
    ∃ e : inverseLimit M.action ≃ₜ* U, ∀ x, e (projection M.action x) = c x := by
  have onto : Function.Surjective c := by
    intro g
    apply (isCompact_range ct).isClosed.closure_subset
    apply closure_mono _ (dense g)
    rintro _ ⟨x,rfl⟩
    exact ⟨_,agree x⟩
  exact comparison _ c ct onto (M.kernel_eq c ct agree)

end MatrixLevels
end
end ACSP.Arithmetic.Principal
