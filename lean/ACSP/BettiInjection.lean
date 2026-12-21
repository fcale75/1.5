import ACSP.BettiCocycles

/-!
# The equivariant comparison with singular cohomology

At a level fixing a cocycle, the singular class and the original
class have the same kernel. Surjectivity of the cocycle presentation
then gives an equivariant injection.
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

variable [Finite I] (M : Model τ X k) (tk : (t:k) ≠ 0)

set_option maxHeartbeats 500000 in
include tk in
theorem value_zero (c : atLevel τ X k q) :
    B.value q c = 0 ↔ M.p c.val = 0 := by
  have eq {n : ℕ} (d : atLevel τ X k n) :
      singularClass (B.level n).cover k d = 0 ↔ M.p d.val = 0 := by
    change (B.level n).cover.classOf k (fromLevel d) = 0 ↔ _
    rw [Singular.Components.class_zero,exact_iff M tk]
    exact ⟨fun h => congrArg (fun v : fullFixed n M.ρ => v.val.val) h,
      fun h => Subtype.ext (Subtype.ext h)⟩
  constructor
  · intro h
    obtain ⟨n,⟨m,hm⟩,fix⟩ := ((B.zero q (singularClass (B.level q).cover k c) h).and_eventually
      (fixed_deep c.val)).exists
    let d : atLevel τ X k n := ⟨c.val,fix⟩
    rw [m.translate c d (by rw [map_one]; rfl)] at hm
    exact (eq d).mp hm
  · intro h
    change B.inc q _ = 0
    rw [(eq c).mpr h,map_zero]

include tk B in
theorem comparison :
    ∃ j : M.V →ₗ[k] V, Function.Injective j ∧ ∀ g v, j (M.ρ g v) = ρ g (j v) := by
  have ker (c : cycles τ X k) : B.cycleMap c = 0 ↔ M.p c = 0 :=
    B.value_zero M tk (representative c)
  obtain ⟨j,hj,h⟩ := descend_injection (A := ↥(cycles τ X k)) (B := M.V) (C := V)
    (k := k) M.p B.cycleMap M.onto ker
  refine ⟨j,hj,?_⟩
  intro g v
  obtain ⟨c,rfl⟩ := M.onto v
  rw [M.equiv,h,h]
  exact B.equivariant g c

end BettiLevels
end
end ACSP.Picard.Sim.Ball
