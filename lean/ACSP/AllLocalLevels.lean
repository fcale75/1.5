import ACSP.NeatProLevels
import ACSP.PullAction

/-! # Restricting a tower over all compact open subgroups to principal levels -/
namespace ACSP.Picard.Sim.Ball
open Filter Topology
open scoped Classical
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime]
local notation "G" => GroupAt ℚ_[t] I

/-- Levels ordered by refinement, with the deeper group larger in this order. -/
def LocalLevel (t : ℕ) [Fact t.Prime] (I : Type) :=
  {K : (Subgroup (GroupAt ℚ_[t] I))ᵒᵈ //
    IsOpen ((OrderDual.ofDual K : Subgroup (GroupAt ℚ_[t] I)) : Set (GroupAt ℚ_[t] I)) ∧
    IsCompact ((OrderDual.ofDual K : Subgroup (GroupAt ℚ_[t] I)) : Set (GroupAt ℚ_[t] I))}
  deriving PartialOrder

namespace LocalLevel
def group (U : LocalLevel t I) : Subgroup G := OrderDual.ofDual U.val

def allows (U V : LocalLevel t I) (a : G) : Prop :=
  ∀ g ∈ U.group, a⁻¹ * g * a ∈ V.group

theorem refine {U V : LocalLevel t I} (h : V ≤ U) : U.allows V 1 := by
  intro g hg
  have le : U.group ≤ V.group := h
  simpa only [inv_one,one_mul,mul_one] using le hg

variable [Finite I]
def principal (t : ℕ) [Fact t.Prime] (I : Type) [Finite I] (q : ℕ) : LocalLevel t I :=
  ⟨OrderDual.toDual (fullLevel t I q), full_open q,
    isCompact_iff_compactSpace.mpr (full_neat_pro q).compact⟩

theorem mono {q n : ℕ} (h : q ≤ n) : principal t I q ≤ principal t I n :=
  show fullLevel t I n ≤ fullLevel t I q from full_anti h

theorem cofinal (U : LocalLevel t I) : ∀ᶠ q in atTop, U ≤ principal t I q := by
  have mem : (U.group : Set G) ∈ 𝓝 1 := U.property.1.mem_nhds U.group.one_mem
  filter_upwards [deep_small mem] with q h
  exact show fullLevel t I q ≤ U.group from fun g hg => h g (mem_full.mp hg)

instance directed : IsDirectedOrder (LocalLevel t I) :=
  ⟨fun U V => by
    obtain ⟨q,h,j⟩ := (U.cofinal.and V.cofinal).exists
    exact ⟨principal t I q,h,j⟩⟩

instance inhabited : Inhabited (LocalLevel t I) := ⟨principal t I 0⟩

end LocalLevel

/-- Cohomology at all compact open levels, with pullbacks for right translations.
No assumption is made that refinement induces an injection. -/
structure LocalTower (t : ℕ) [Fact t.Prime] (I k : Type) [Field k] (A : LocalLevel t I → Type)
    [∀ U, AddCommGroup (A U)] [∀ U, Module k (A U)] where
  pull : ∀ {U V} {a : GroupAt ℚ_[t] I}, LocalLevel.allows U V a → A V →ₗ[k] A U
  fix : ∀ {U a} (h : LocalLevel.allows U U a), a ∈ U.group → ∀ x, pull h x = x
  comp : ∀ {U V W a b c} (h : LocalLevel.allows U V a) (j : LocalLevel.allows W U b)
    (p : LocalLevel.allows W V c), b*a = c → ∀ x, pull j (pull h x) = pull p x

end
end ACSP.Picard.Sim.Ball
