import ACSP.BettiInjection
import ACSP.BallQuotientMaps
import ACSP.PullAction

/-!
# The direct limit of ordinary H¹ of the orbit spaces

The group acts by pullback along right translations. In order to
compare this concrete limit with the cocycles we need only the
properly discontinuous free action at the principal levels.
-/
namespace ACSP.Picard.Sim.Ball
open Singular
noncomputable section
variable {Γ I : Type} [Group Γ] {t : ℕ} [Fact t.Prime] {τ : Γ →* GroupAt ℚ_[t] I}
    {X k : Type} [MulAction Γ X] [Field k] {q : ℕ}
local notation "G" => GroupAt ℚ_[t] I
open Labels Topology Filter
variable {m n : ℕ} {a b : GroupAt ℚ_[t] I}
variable {D : Type} [TopologicalSpace D] [MulAction Γ D]

instance PullSystem.limitAdd {A : ℕ → Type} [∀ q, AddCommGroup (A q)]
    [∀ q, Module k (A q)] (S : PullSystem t I k A) :
    AddCommGroup S.Limit := Module.DirectLimit.addCommGroup A S.res

namespace Copies

def cohomology (τ : Γ →* G) (X D k : Type) [MulAction Γ X]
    [TopologicalSpace D] [MulAction Γ D] [Field k] :
    PullSystem t I k (fun q => H1 (Base τ X D q) k) where
  pull h := pullback h.proj k
  fix := by
    intro q a h ha x
    rw [h.proj_fix ha]
    obtain ⟨c,rfl⟩ := (Singular.boundary (Base τ X D q) k).range.mkQ_surjective x
    rfl
  comp := by
    intro q n m a b c h j p e x
    subst c
    obtain ⟨v,rfl⟩ := (Singular.boundary (Base τ X D q) k).range.mkQ_surjective x
    rw [show p.proj (τ := τ) (X := X) (D := D) =
      (h.proj (τ := τ) (X := X) (D := D)).comp j.proj from (h.proj_comp j).symm]
    rfl

variable [PathConnectedSpace D] [T2Space D] [LocallyCompactSpace D] [ContinuousConstSMul Γ D]
    [∀ l, ProperlyDiscontinuousSMul Γ (Copies τ X D l)]
    [∀ l, IsCancelSMul Γ (Copies τ X D l)] [Finite I]

def levels : BettiLevels (k := k) (V := (cohomology τ X D k).Limit) τ X (cohomology τ X D k).rep where
  level q := space (D := D) (q := q)
  inc q := (cohomology τ X D k).inc q
  zero := by
    intro q x hx
    apply Filter.Eventually.frequently
    filter_upwards [(cohomology τ X D k).inc_zero x hx] with n hn
    obtain ⟨h,eq⟩ := hn
    exact ⟨(Admits.refine h).levelMap (D := D),eq⟩
  pull := by
    intro q a
    filter_upwards [Admits.deep q a] with n h
    exact ⟨h.levelMap (D := D),fun x => ((cohomology τ X D k).apply_inc h x).symm⟩

theorem injection (M : Model τ X k) (tk : (t : k) ≠ 0) :
    ∃ j : M.V →ₗ[k] (cohomology τ X D k).Limit, Function.Injective j ∧
      ∀ g v, j (M.ρ g v) = (cohomology τ X D k).rep g (j v) :=
  (levels (D := D)).comparison M tk

end Copies
end
end ACSP.Picard.Sim.Ball
