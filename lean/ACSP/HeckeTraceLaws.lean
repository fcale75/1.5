import ACSP.HeckeCoverDegree
import ACSP.PrincipalCofinality

/-! # Trace through the two maps in the correspondence

Use transitivity, degree on classes pulled up from below, and
invariance under automorphisms over the base. No compatibility
between the two Hecke actions is assumed. -/
namespace ACSP.Picard.Sim.Ball
open CosetInduction Filter
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {q n : ℕ} {g : GroupAt ℚ_[t] I}
local notation "G" => GroupAt ℚ_[t] I
local notation "K" q => fullLevel t I q
local notation "P" q => LocalLevel.principal t I q
open PullSystem.Descent LocalLevel
local notation "L" q:max g:max => LocalLevel.intersection q g
local notation "dc" q:max g:max => DoubleCoset.mk (fullLevel t I q) (fullLevel t I q) g
variable {A : LocalLevel t I → Type} [∀ U, AddCommGroup (A U)] [∀ U, Module k (A U)]
    {T : LocalTower t I k A}

structure LevelTrace (T : LocalTower t I k A) where
  push : ∀ {U V : LocalLevel t I}, U ≤ V → A V →ₗ[k] A U
  degree : ∀ {U V} (e : U ≤ V) (x : A U),
    push e (T.res U V e x) = V.group.relIndex U.group • x
  transitive : ∀ {U V W : LocalLevel t I} (e : U ≤ V) (f : V ≤ W) (x : A W),
    push (le_trans e f) x = push e (push f x)
  deck : ∀ {q n : ℕ} (e : q ≤ n) {a : G} (ha : a ∈ K q) (x : A (P n)),
    push (LocalLevel.mono e) (T.restriction.pull (principal_deck ha n) x) =
      push (LocalLevel.mono e) x

namespace LevelTrace
variable (tr : LevelTrace T)

def correspondence (q : ℕ) (g : G) : Module.End k (A (P q)) :=
  (tr.push (left_leg q g)).comp (T.pull (right_leg q g))

theorem deep_trace (e : q ≤ n) (h : Admits n q g) (x : A (P q)) :
    tr.push (LocalLevel.mono e) (T.restriction.pull h x) =
      (K n).relIndex (L q g).group • tr.correspondence q g x := by
  let f := below_intersection e h
  have eq : T.restriction.pull h x =
      T.res _ _ f (T.pull (right_leg q g) x) :=
    (T.comp (right_leg q g) (LocalLevel.refine f)
      (show (P n).allows (P q) g from h) (one_mul g) x).symm
  rw [eq,tr.transitive (left_leg q g) f,tr.degree,map_nsmul]
  rfl

theorem coset_trace (e : q ≤ n) (h : Admits n q g)
    {w : G} (hw : Admits n q w) (same : (dc q g) = (dc q w)) (x : A (P q)) :
    tr.push (LocalLevel.mono e) (T.restriction.pull hw x) =
      tr.push (LocalLevel.mono e) (T.restriction.pull h x) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := DoubleCoset.eq.mp same
  have j := principal_deck ha n
  have f := principal_deck hb q
  have eq := T.restriction.comp (f.comp h) j hw
    (mul_assoc a g b).symm x
  rw [← eq,tr.deck e ha,← T.restriction.comp f h (f.comp h) rfl,T.restriction.fix f hb]

end LevelTrace
end
end ACSP.Picard.Sim.Ball
