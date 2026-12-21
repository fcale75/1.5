import ACSP.BettiLevels

/-!
# Singular classes of smooth cocycles

Evaluate the singular class at any level fixing the cocycle.
Pass to a common deeper level to prove independence of level
and compatibility with all right translations.
-/
namespace ACSP.Picard.Sim.Ball
open Singular
noncomputable section
variable {Γ I : Type} [Group Γ] {t : ℕ} [Fact t.Prime] {τ : Γ →* GroupAt ℚ_[t] I}
    {X k : Type} [MulAction Γ X] [Field k] {q : ℕ}
local notation "G" => GroupAt ℚ_[t] I
open Labels Topology Filter

namespace BettiLevels
variable {V : Type} [AddCommGroup V] [Module k V] {ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V}
    (B : BettiLevels τ X ρ)

def value (q : ℕ) : atLevel τ X k q →ₗ[k] V :=
  (B.inc q).comp (singularClass (B.level q).cover k)

theorem moved (a : G) (c : atLevel τ X k q) :
    ∀ᶠ n : ℕ in atTop, ∀ d : atLevel τ X k n, d.val = onCycles τ X k a c.val →
      B.value n d = ρ a (B.value q c) := by
  filter_upwards [B.pull q a] with n hn
  obtain ⟨m,hm⟩ := hn
  intro d e
  change B.inc n _ = ρ a (B.inc q _)
  rw [← hm,m.translate c d e]

def depth (c : cycles τ X k) : ℕ := (fixed_deep c).exists.choose

def representative (c : cycles τ X k) : atLevel τ X k (depth c) :=
  ⟨c,(fixed_deep c).exists.choose_spec⟩

def image (c : cycles τ X k) := B.value (depth c) (representative c)

theorem deeper (c : atLevel τ X k q) :
    ∀ᶠ n : ℕ in atTop, ∀ d : atLevel τ X k n, d.val = c.val →
      B.value n d = B.value q c := by
  filter_upwards [B.moved 1 c] with n hn
  rw [map_one,map_one] at hn
  exact hn

theorem image_of_level (c : atLevel τ X k q) :
    B.image c.val = B.value q c := by
  obtain ⟨n,hn,hf,hc⟩ := ((B.deeper c).and
    ((fixed_deep c.val).and (B.deeper (representative c.val)))).exists
  let d : atLevel τ X k n := ⟨c.val,hf⟩
  exact (hc d rfl).symm.trans (hn d rfl)

theorem equivariant (a : G) (c : cycles τ X k) :
    B.image (onCycles τ X k a c) = ρ a (B.image c) := by
  obtain ⟨n,hn,fix⟩ := ((B.moved a (representative c)).and
    (fixed_deep (onCycles τ X k a c))).exists
  let d : atLevel τ X k n := ⟨_,fix⟩
  exact (B.image_of_level d).trans (hn d rfl)

def cycleMap : cycles τ X k →ₗ[k] V where
  toFun := B.image
  map_add' c d := by
    obtain ⟨n,hc,hd⟩ := ((fixed_deep c).and (fixed_deep d)).exists
    let x : atLevel τ X k n := ⟨c,hc⟩
    let y : atLevel τ X k n := ⟨d,hd⟩
    exact (B.image_of_level (x+y)).trans ((map_add _ _ _).trans
      (congrArg₂ (· + ·) (B.image_of_level x).symm (B.image_of_level y).symm))
  map_smul' r c := by
    let x := representative c
    exact (B.image_of_level (r • x)).trans (map_smul _ _ _)

end BettiLevels
end
end ACSP.Picard.Sim.Ball
