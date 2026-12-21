import ACSP.BallSingular
import ACSP.PrincipalLimit

/-!
# Cohomology of the tower of ordinary topological quotients

At each level take a quotient covering with the prescribed component
labels. A map from a smaller level carrying the label (x,g) to (x,ga)
acts on singular cohomology by pullback.
-/
namespace ACSP.Picard.Sim.Ball
open Singular
noncomputable section
variable {Γ I : Type} [Group Γ] {t : ℕ} [Fact t.Prime] {τ : Γ →* GroupAt ℚ_[t] I}
    {X k : Type} [MulAction Γ X] [Field k] {q : ℕ}
local notation "G" => GroupAt ℚ_[t] I
open Labels Topology Filter

structure SpaceAt (τ : Γ →* G) (X : Type) [MulAction Γ X] (q : ℕ) where
  E : Type
  Y : Type
  [up : TopologicalSpace E]
  [base : TopologicalSpace Y]
  [act : MulAction Γ E]
  cover : Components Γ E Y (Labels τ X q)

attribute [instance] SpaceAt.up SpaceAt.base SpaceAt.act

variable {n : ℕ}

structure LevelMap (U : SpaceAt τ X n) (V : SpaceAt τ X q) (a : G) where
  f : C(U.Y,V.Y)
  lift : C(U.E,V.E)
  comm : ∀ e, V.cover.p (lift e) = f (U.cover.p e)
  act : ∀ (γ : Γ) e, lift (γ • e) = γ • lift e
  move : ∀ e x g, U.cover.label e = atPoint τ n x g →
    V.cover.label (lift e) = atPoint τ q x (g*a)

namespace LevelMap
variable {U : SpaceAt τ X n} {V : SpaceAt τ X q} {a : GroupAt ℚ_[t] I} (m : LevelMap U V a)

theorem translate (c : atLevel τ X k q) (d : atLevel τ X k n)
    (e : d.val = onCycles τ X k a c.val) :
    pullback m.f k (singularClass V.cover k c) = singularClass U.cover k d := by
  apply Components.natural V.cover U.cover m.f m.lift m.comm m.act (fromLevel c) (fromLevel d)
  intro γ y
  obtain ⟨x,g,hg⟩ := every (U.cover.label y)
  rw [m.move y x g hg,hg,fromLevel_point,fromLevel_point,e]
  rfl

end LevelMap

theorem fixed_deep (c : cycles τ X k) :
    ∀ᶠ n : ℕ in atTop, c ∈ atLevel τ X k n := by
  have h : {g | onCycles τ X k g c = onCycles τ X k 1 c} ∈ 𝓝 (1:G) :=
    (cycles_smooth τ X k c).eventually_eq 1
  rw [map_one] at h
  filter_upwards [deep_small h] with n hn
  exact fun g hg => hn g (mem_full.mp hg)

variable {V : Type} [AddCommGroup V] [Module k V]

structure BettiLevels (τ : Γ →* G) (X : Type) [MulAction Γ X] (ρ : G →* V ≃ₗ[k] V) where
  level : ∀ q, SpaceAt τ X q
  inc : ∀ q, H1 (level q).Y k →ₗ[k] V
  zero : ∀ q c, inc q c = 0 → ∃ᶠ n in atTop, ∃ m : LevelMap (level n) (level q) 1,
    pullback m.f k c = 0
  pull : ∀ q a, ∀ᶠ n : ℕ in atTop, ∃ m : LevelMap (level n) (level q) a,
    ∀ c, inc n (pullback m.f k c) = ρ a (inc q c)

end
end ACSP.Picard.Sim.Ball
