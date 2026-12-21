import ACSP.BettiFixed
import ACSP.RegularVanishing

/-! # The action of the spectral center on ordinary cohomology at finite level

The inclusion into the tower identifies its source with the invariants
of the principal subgroup. Hence the action of the center descends and
is uniquely characterized by compatibility with the inclusion.
-/
namespace ACSP.Picard.Sim.Ball
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {A : ℕ → Type} [∀ q, AddCommGroup (A q)] [∀ q, Module k (A q)]
    {S : PullSystem t I k A}

structure PullSystem.Descent (S : PullSystem t I k A) : Prop where
  inj : ∀ n, Function.Injective (S.inc n)
  fixed : ∀ n (v : S.Limit), (∀ a ∈ fullLevel t I n, S.rep a v = v) → ∃ x, S.inc n x = v

namespace Copies
variable {Γ : Type} [Group Γ] {τ : Γ →* GroupAt ℚ_[t] I}
    {X : Type} [MulAction Γ X] {D : Type} [TopologicalSpace D] [ContractibleSpace D] [T2Space D]
    [LocallyCompactSpace D] [MulAction Γ D] [ContinuousConstSMul Γ D]
    [∀ n, ProperlyDiscontinuousSMul Γ (Copies τ X D n)]
    [∀ n, IsCancelSMul Γ (Copies τ X D n)]

theorem descent (tk : (t:k) ≠ 0) : (cohomology τ X D k).Descent where
  inj := level_injective tk
  fixed _ _ := lift_fixed tk

end Copies

namespace PullSystem.Descent
variable (d : S.Descent) (P : SpectralData t I k) (n : ℕ)
attribute [local instance] SpectralData.ringZ

include d in
theorem preserves (z : P.Z) (x : A n) :
    ∃ y, S.inc n y = P.center.act S.rep S.smooth z (S.inc n x) := by
  apply d.fixed
  intro a ha
  have h : S.rep a (S.inc n x) = S.inc n x := S.fixed ha x
  rw [P.center.commutes,h]

def levelAct (d : S.Descent) (P : SpectralData t I k) (n : ℕ) :
    P.Z →+* Module.End k (A n) := by
  choose f hf using d.preserves P n
  let g : P.Z → Module.End k (A n) := fun z => {
    toFun := f z
    map_add' := by
      intro x y
      apply d.inj n
      simp only [map_add,hf]
    map_smul' := by
      intro c x
      apply d.inj n
      rw [hf,map_smul,map_smul,map_smul,hf]
      rfl }
  have e (z : P.Z) (x : A n) : S.inc n (g z x) = P.center.act S.rep S.smooth z (S.inc n x) :=
    hf z x
  exact {
    toFun := g
    map_zero' := by
      ext x
      apply d.inj n
      rw [e,map_zero,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]
    map_one' := by
      ext x
      apply d.inj n
      rw [e,map_one]
      rfl
    map_add' := by
      intro a b
      ext x
      apply d.inj n
      rw [e,map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,e,e]
    map_mul' := by
      intro a b
      ext x
      apply d.inj n
      rw [e,map_mul,Module.End.mul_apply,Module.End.mul_apply,e,e] }

theorem inc_act (z : P.Z) (x : A n) :
    S.inc n (d.levelAct P n z x) = P.center.act S.rep S.smooth z (S.inc n x) :=
  (d.preserves P n z x).choose_spec

theorem unique (f : P.Z →+* Module.End k (A n))
    (h : ∀ z x, S.inc n (f z x) = P.center.act S.rep S.smooth z (S.inc n x)) :
    f = d.levelAct P n := by
  ext z x
  exact d.inj n ((h z x).trans (d.inc_act P n z x).symm)

end PullSystem.Descent
end
end ACSP.Picard.Sim.Ball
