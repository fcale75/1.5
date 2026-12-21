import ACSP.ComplexUniformization

/-! # The two comparison inputs separate from vanishing

Y is intended to be the complex points of the Shimura variety,
B its ordinary geometric degree one with finite coefficients.
The inputs are complex uniformization, finiteness, and natural
comparison for the maps of varieties. No Hecke action is supplied. -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular
open scoped TensorProduct
noncomputable section
variable {I Γ R D F : Type} [Group Γ] [Group R] [TopologicalSpace D] [MulAction Γ D]
    [Field F] {t : ℕ} [Fact t.Prime] [Fintype I]
    {δ : Γ →* R} {τ : Γ →* GroupAt ℚ_[t] I} {U : Subgroup R}
    {B : ℕ → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module F (B q)]
    {T : PullSystem t I F B} {Y : ℕ → Type} [∀ q, TopologicalSpace (Y q)]
local notation "K" => LocalLevel.principal t I
local notation "X" q => Space δ τ U D (K q)
local notation "G" => GroupAt ℚ_[t] I

structure OrdinaryRealization (δ : Γ →* R) (τ : Γ →* GroupAt ℚ_[t] I) (U : Subgroup R)
    (D : Type) [TopologicalSpace D] [MulAction Γ D] (F : Type) [Field F] where
  points : ℕ → Type
  [space : ∀ q, TopologicalSpace (points q)]
  uniform : Uniformization δ τ U D points
  degreeOne : ℕ → Type
  [group : ∀ q, AddCommGroup (degreeOne q)]
  [coeff : ∀ q, Module F (degreeOne q)]
  system : PullSystem t I F degreeOne
  finite : ∀ q, Finite (degreeOne q)
  comparison : ∀ q, H1 (points q) F ≃ₗ[F] degreeOne q
  natural : ∀ {n q : ℕ} {a : GroupAt ℚ_[t] I} (h : Admits n q a) (x : H1 (points q) F),
    comparison n (pullback (uniform.changeLevel h) F x) = system.pull h (comparison q x)

attribute [local instance] OrdinaryRealization.space OrdinaryRealization.group OrdinaryRealization.coeff

namespace OrdinaryRealization
variable {k : Type} [Field k] [Algebra F k] (C : OrdinaryRealization δ τ U D F)

def vanishing (P : ParabolicCenter t I k) : Prop :=
  ∀ e : (C.system.extend k).Descent, e.convolutionVanishing P

theorem descent (d : (cohomology δ τ U D k).restriction.Descent) :
    (C.system.extend k).Descent :=
  descent_geometric k (finiteMap C.uniform C.comparison C.natural) C.finite
    (finiteMap_onto C.uniform C.comparison C.natural) d

theorem vanishing_iff (P : ParabolicCenter t I k)
    (d : (cohomology δ τ U D k).restriction.Descent) :
    C.vanishing P ↔ d.geometricVanishing P :=
  (compare_ordinary k (finiteMap C.uniform C.comparison C.natural) C.finite
    (finiteMap_onto C.uniform C.comparison C.natural) d P).symm

end OrdinaryRealization
end
end ACSP.Picard.Sim.Ball.DoubleCosets
