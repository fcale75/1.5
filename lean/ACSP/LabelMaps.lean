import ACSP.BettiLevels

/-!
# Right translation on the component labels

The translation by a gives a map from level n to level q once
a⁻¹ K(n) a is contained in K(q). Such n include every sufficiently
large integer.
-/
namespace ACSP.Picard.Sim.Ball
open Singular
noncomputable section
variable {Γ I : Type} [Group Γ] {t : ℕ} [Fact t.Prime] {τ : Γ →* GroupAt ℚ_[t] I}
    {X k : Type} [MulAction Γ X] [Field k] {q : ℕ}
local notation "G" => GroupAt ℚ_[t] I
open Labels Topology Filter
variable {m n : ℕ} {a b : GroupAt ℚ_[t] I}

def Admits (n q : ℕ) (a : G) : Prop :=
  ∀ u ∈ fullLevel t I n, a⁻¹ * u * a ∈ fullLevel t I q

namespace Admits

theorem refine (h : q ≤ n) : Admits n q (1 : G) := by
  intro u hu
  simpa only [inv_one,one_mul,mul_one] using full_anti h hu

theorem comp (h : Admits n q a) (j : Admits m n b) : Admits m q (b*a) := by
  intro u hu
  simpa only [mul_inv_rev,mul_assoc] using h _ (j u hu)

theorem deep [Finite I] (q : ℕ) (a : G) :
    ∀ᶠ n : ℕ in atTop, Admits n q a := by
  have continuous : Continuous (fun u : G => a⁻¹ * u * a) := by fun_prop
  have mem : {u : G | a⁻¹ * u * a ∈ fullLevel t I q} ∈ 𝓝 (1:G) :=
    ((full_open q).preimage continuous).mem_nhds (by simp)
  filter_upwards [deep_small mem] with n hn
  exact fun g hg => hn g (mem_full.mp hg)

def move (h : Admits n q a) (z : Labels τ X n) : Labels τ X q :=
  ⟨z.away,Quotient.lift (fun g : G => (QuotientGroup.mk (g*a) : G ⧸ fullLevel t I q))
    (by
      intro g g' e
      apply QuotientGroup.eq.mpr
      simpa only [mul_inv_rev,mul_assoc] using h _ (QuotientGroup.leftRel_apply.mp e))
    z.localCoset⟩

omit [MulAction Γ X] in
theorem point (h : Admits n q a) (x : X) (g : G) :
    h.move (atPoint τ n x g) = atPoint τ q x (g*a) := rfl

theorem equivariant (h : Admits n q a) (γ : Γ) (z : Labels τ X n) :
    h.move (γ • z) = γ • (h.move z) := by
  obtain ⟨x,g,rfl⟩ := every z
  change atPoint τ q (γ • x) (τ γ * g * a) = atPoint τ q (γ • x) (τ γ * (g*a))
  rw [mul_assoc]

end Admits

end
end ACSP.Picard.Sim.Ball
