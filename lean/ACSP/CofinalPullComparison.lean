import ACSP.GenericTowerVanishing

/-! # Comparing direct limits when the charts are only available at small levels -/
namespace ACSP.Picard.Sim.Ball
open Filter CosetInduction LocalInertia Weil Generation ClassSet
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime]
    {A B : ℕ → Type} [∀ q, AddCommGroup (A q)] [∀ q, Module k (A q)]
    [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    {S : PullSystem t I k A} {T : PullSystem t I k B}
    {m n q : ℕ}
local notation "G" => GroupAt ℚ_[t] I

structure CofinalComparison (m : ℕ) (S : PullSystem t I k A) (T : PullSystem t I k B) where
  map : ∀ q, m ≤ q → A q →ₗ[k] B q
  inj : ∀ q h, Function.Injective (map q h)
  natural : ∀ {n q : ℕ} {a : GroupAt ℚ_[t] I} (h : Admits n q a) hn hq x,
    map n hn (S.pull h x) = T.pull h (map q hq x)

namespace CofinalComparison
variable (f : CofinalComparison m S T)

def atLevel (q : ℕ) : A q →ₗ[k] T.Limit :=
  (T.inc (max m q)).comp ((f.map _ (le_max_left m q)).comp (S.res q _ (le_max_right m q)))

theorem at_larger (hq : q ≤ n) (hn : m ≤ n) (x : A q) :
    f.atLevel q x = T.inc n (f.map n hn (S.res q n hq x)) := by
  have h : max m q ≤ n := max_le hn hq
  unfold atLevel
  rw [LinearMap.comp_apply,LinearMap.comp_apply,← T.inc_res h,
    ← S.system.map_map (le_max_right m q) h x]
  exact congrArg (T.inc n) (f.natural (Admits.refine h) hn (le_max_left m q) _).symm

theorem compatible (q n : ℕ) (le : q ≤ n) (x : A q) :
    f.atLevel n (S.res q n le x) = f.atLevel q x := by
  have h := le_max_left m n
  have j := le_max_right m n
  rw [f.at_larger j h,f.at_larger (le.trans j) h,S.system.map_map le j]

def lift : S.Limit →ₗ[k] T.Limit :=
  Module.DirectLimit.lift k ℕ A S.res f.atLevel f.compatible

theorem lift_inc (hq : m ≤ q) (x : A q) :
    f.lift (S.inc q x) = T.inc q (f.map q hq x) := by
  have e : f.lift (S.inc q x) = f.atLevel q x :=
    Module.DirectLimit.lift_of f.atLevel f.compatible x
  rw [e,f.at_larger (le_refl q) hq,S.system.map_self]

theorem represent (S : PullSystem t I k A) (m : ℕ) (x : S.Limit) :
    ∃ q, m ≤ q ∧ ∃ y, x = S.inc q y := by
  obtain ⟨q,y,rfl⟩ := Module.DirectLimit.exists_of x
  exact ⟨max m q,le_max_left _ _,_,(S.inc_res (le_max_right m q) y).symm⟩

theorem injective : Function.Injective f.lift := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨q,hq,y,rfl⟩ := represent S m x
  rw [f.lift_inc hq]
  intro h
  obtain ⟨n,le,e⟩ := (T.inc_zero _ h).exists
  have z : S.res q n le y = 0 :=
    f.inj n (hq.trans le) ((f.natural (Admits.refine le) (hq.trans le) hq y).trans
      (e.trans (map_zero _).symm))
  rw [← S.inc_res le,z,map_zero]

theorem intertwine [Fintype I] (g : G) (x : S.Limit) :
    f.lift (S.rep g x) = T.rep g (f.lift x) := by
  obtain ⟨q,hq,y,rfl⟩ := represent S m x
  obtain ⟨n,hn,h⟩ := ((eventually_ge_atTop m).and (Admits.deep q g)).exists
  change f.lift (S.action g (S.inc q y)) = T.action g (f.lift (S.inc q y))
  rw [S.apply_inc h,f.lift_inc hn,f.lift_inc hq,T.apply_inc h,f.natural h hn hq]

end CofinalComparison
end
end ACSP.Picard.Sim.Ball
