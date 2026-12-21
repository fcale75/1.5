import ACSP.DoubleScalarComparison
import ACSP.ConvolutionTransport

/-! # Ordinary comparison at finite levels

Take a finite coefficient comparison, natural for the maps between
principal levels. On extending scalars, the comparison identifies
the localizations for the full Hecke centre. No finiteness input on the
number of components or on arithmetic subgroups is needed here. -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular
open scoped TensorProduct
noncomputable section
variable {I Γ R D F : Type} [Group Γ] [Group R] [TopologicalSpace D] [MulAction Γ D]
    [Field F] {t : ℕ} [Fact t.Prime] [Fintype I]
    {δ : Γ →* R} {τ : Γ →* GroupAt ℚ_[t] I} {U : Subgroup R}
    {B : ℕ → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module F (B q)]
    {T : PullSystem t I F B}
    (k : Type) [Field k] [Algebra F k]
local notation "K" => LocalLevel.principal t I
local notation "X" q => Space δ τ U D (K q)
local notation "S" L => LocalTower.restriction (cohomology δ τ U D L)
variable (f : FiniteComparison (cohomology δ τ U D F).restriction T) (fin : ∀ q, Finite (B q))

open CosetInduction
variable (onto : ∀ q, Function.Surjective (f.map q (full_neat_pro q)))

include f fin onto in
theorem descent_geometric (d : (S k).Descent) : (T.extend k).Descent :=
  (extendComparison k f fin).descent d (extendComparison_onto k f fin onto)

include f fin onto in
theorem same_localization (d : (S k).Descent) (e : (T.extend k).Descent)
    (q : ℕ) (m : Ideal (Subring.center (HeckeFunction (fullLevel t I q) k))) [m.IsMaximal] :
    d.convolutionZero q m ↔ e.convolutionZero q m :=
  (extendComparison k f fin).zero_iff d e (extendComparison_onto k f fin onto) q m

include f fin onto in
theorem compare_ordinary (d : (S k).Descent) (P : ParabolicCenter t I k) :
    d.geometricVanishing P ↔
      ∀ e : (T.extend k).Descent, e.convolutionVanishing P := by
  rw [← d.convolutionVanishing_iff P]
  have both := fun e => (extendComparison k f fin).vanishing_iff d e
    (extendComparison_onto k f fin onto) P
  exact ⟨fun h e => (both e).mp h,
    fun h => (both (descent_geometric k f fin onto d)).mpr (h _)⟩

end
end ACSP.Picard.Sim.Ball.DoubleCosets
