import ACSP.PrincipalVectorSupport
import ACSP.BettiHecke

/-! # A finite Hecke action suffices without descent of the tower

Test a central operator at a refinement where all its cosets give
pullback maps. The level map into the limit then intertwines the
operator, even if that level map has a kernel. -/
namespace ACSP.Picard.Sim.Ball.LocalTower
open LocalInertia
noncomputable section
variable {I F k : Type} [Field F] [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
attribute [local instance] InductionSupport.ringZ InductionSupport.algZ
variable {A : LocalLevel t I → Type} [∀ U, AddCommGroup (A U)] [∀ U, Module k (A U)]
    (M : LocalTower t I k A) (P : InductionSupport t I k)


open Filter LocalLevel
open scoped Classical
local notation "towerZ" => Module.compHom M.Limit (P.center.act M.rep M.smooth)


open CosetInduction
local notation "K" => LocalLevel.principal t I

structure FiniteAction (q : ℕ) where
  act : P.Z →+* Module.End k (A (K q))
  formula : ∀ z x,
    let w := coefficients (fullLevel t I q) P.center (full_open q) z
    ∃ n, ∃ le : q ≤ n, ∃ h : ∀ i : w.support, Admits n q i.val.out,
      M.restriction.res q n le (act z x) =
        ∑ i : w.support, w i.val • M.restriction.pull (h i) x

variable {M P} {q : ℕ} (a : M.FiniteAction P q)

theorem FiniteAction.commute (z : P.Z) (x : A (K q)) :
    M.inc (K q) (a.act z x) = P.center.act M.rep M.smooth z (M.inc (K q) x) := by
  have fix (g) (hg : g ∈ fullLevel t I q) : M.rep g (M.inc (K q) x) = M.inc (K q) x := by
    rw [← M.on_inc,← M.intertwine]
    exact congrArg M.toFull (M.restriction.fixed hg x)
  obtain ⟨n,le,h,formula⟩ := a.formula z x
  have eq := congrArg (M.inc (K n)) formula
  rw [← M.on_inc, M.restriction.inc_res,M.on_inc,map_sum] at eq
  rw [finite_formula (fullLevel t I q) (full_open q) P.center M.rep M.smooth z fix
    (fun i => i.out) (fun i => QuotientGroup.out_eq' i),← Finset.sum_attach,eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,← M.act_on_principal (h i)]

def FiniteAction.zero (S : Submonoid P.Z) : Prop :=
  let _ : Module P.Z (A (K q)) := Module.compHom (A (K q)) a.act
  Subsingleton (LocalizedModule S (A (K q)))

theorem FiniteAction.kill {S : Submonoid P.Z} (h : a.zero S) (x : A (K q)) :
    ∃ z : S, P.center.act M.rep M.smooth z.val (M.inc (K q) x) = 0 := by
  let _ : Module P.Z (A (K q)) := Module.compHom (A (K q)) a.act
  have e : LocalizedModule.mk x (1 : S) = LocalizedModule.mk (0 : A (K q)) 1 :=
    (show Subsingleton (LocalizedModule S (A (K q))) from h).elim _ _
  obtain ⟨z,hz⟩ := LocalizedModule.mk_eq.mp e
  rw [one_smul,one_smul,smul_zero] at hz
  refine ⟨z,?_⟩
  rw [← a.commute,show a.act z.val x = 0 from hz,map_zero]

end
end ACSP.Picard.Sim.Ball.LocalTower
