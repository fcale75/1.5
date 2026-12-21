import ACSP.LabelMaps
import Mathlib.Algebra.Colimit.Module

/-!
# Cohomology in a tower with right translations

A class at level q may be translated by a and pulled back to
any n with a⁻¹ K(n) a ≤ K(q). In the direct limit, all choices
of such n give the same class.
-/
namespace ACSP.Picard.Sim.Ball
open Filter
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] {n m q : ℕ}
    {A : ℕ → Type} [∀ q, AddCommGroup (A q)] [∀ q, Module k (A q)]
    {a b c : GroupAt ℚ_[t] I}
local notation "G" => GroupAt ℚ_[t] I

structure PullSystem (t : ℕ) [Fact t.Prime] (I k : Type) [Field k] (A : ℕ → Type)
    [∀ q, AddCommGroup (A q)] [∀ q, Module k (A q)] where
  pull : ∀ {q n} {a : GroupAt ℚ_[t] I}, Admits n q a → A q →ₗ[k] A n
  fix : ∀ {q} {a : GroupAt ℚ_[t] I} (h : Admits q q a), a ∈ fullLevel t I q → ∀ x, pull h x = x
  comp : ∀ {q n m} {a b c : GroupAt ℚ_[t] I} (h : Admits n q a) (j : Admits m n b)
    (p : Admits m q c), b*a = c → ∀ x, pull j (pull h x) = pull p x

namespace PullSystem
variable (S : PullSystem t I k A)

def res (q n : ℕ) (h : q ≤ n) : A q →ₗ[k] A n := S.pull (Admits.refine h)

instance system : DirectedSystem A (fun i j h => ⇑(S.res i j h)) where
  map_self _ x := S.fix _ (Subgroup.one_mem _) x
  map_map _ _ _ _ _ x := S.comp _ _ _ (one_mul _) x

abbrev Limit := Module.DirectLimit A S.res

def inc (q : ℕ) : A q →ₗ[k] S.Limit := Module.DirectLimit.of k ℕ A S.res q

theorem inc_res (h : q ≤ n) (x : A q) : S.inc n (S.res q n h x) = S.inc q x :=
  Module.DirectLimit.of_f

theorem inc_zero (x : A q) (hx : S.inc q x = 0) :
    ∀ᶠ n : ℕ in atTop, ∃ h : q ≤ n, S.res q n h x = 0 := by
  obtain ⟨m,h,hm⟩ := Module.DirectLimit.of.zero_exact hx
  filter_upwards [eventually_ge_atTop m] with n j
  refine ⟨h.trans j,?_⟩
  exact (S.system.map_map h j x).symm.trans ((congrArg (S.res m n j) hm).trans (map_zero _))

theorem same (h : Admits n q a) (p : Admits m q a) (x : A q) :
    S.inc n (S.pull h x) = S.inc m (S.pull p x) := by
  obtain ⟨r,u,v⟩ := exists_ge_ge n m
  have w : Admits r q a := fun g hg => h g (full_anti u hg)
  rw [← S.inc_res u,← S.inc_res v]
  exact (congrArg (S.inc r) (S.comp h (Admits.refine u) w (one_mul a) x)).trans
    (congrArg (S.inc r) (S.comp p (Admits.refine v) w (one_mul a) x)).symm

end PullSystem
end
end ACSP.Picard.Sim.Ball
