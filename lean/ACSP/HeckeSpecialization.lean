import ACSP.FiniteHeckeAction
import ACSP.HeckeCenterAction

/-! # Specializing any commutative algebra of Hecke operators

Reversal of multiplication makes no difference on a commutative
algebra. When a smooth central action is available this is the same
action on ordinary cohomology as restriction to invariants.
-/
namespace ACSP.Picard.Sim.Ball.PullSystem.Descent
open CosetInduction Filter
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {B : ℕ → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    {S : PullSystem t I k B} (d : S.Descent) (q : ℕ)
local notation "G" => GroupAt ℚ_[t] I
local notation "K" => fullLevel t I q
local notation "M" => ((G) ⧸ K) →₀ k
local notation "H" => hecke (K) k
local notation "δ" => origin t I k q

variable {Z : Type} [CommRing Z]

def specializeLevel (d : S.Descent) (q : ℕ)
    (u : Z →+* hecke (fullLevel t I q) k) : Z →+* Module.End k (B q) where
  toFun z := d.heckeOp q (u z)
  map_zero' := by
    apply LinearMap.ext
    intro x
    apply d.inj q
    change S.inc q (d.operate q (u 0) x) = S.inc q 0
    rw [d.apply_operate,map_zero,map_zero]
    exact map_zero _
  map_one' := by
    apply LinearMap.ext
    intro x
    apply d.inj q
    change S.inc q (d.operate q (u 1) x) = S.inc q x
    rw [d.apply_operate,map_one]
    exact orbit_origin (S := S) q x
  map_add' := by
    intro z w
    apply LinearMap.ext
    intro x
    apply d.inj q
    change S.inc q (d.operate q (u (z+w)) x) =
      S.inc q (d.operate q (u z) x + d.operate q (u w) x)
    rw [map_add,map_add,d.apply_operate,d.apply_operate,d.apply_operate]
    exact map_add _ _ _
  map_mul' := by
    intro z w
    rw [mul_comm z w,map_mul,d.reversed]

attribute [local instance] SpectralData.ringZ
theorem agreement (P : SpectralData t I k) :
    d.specializeLevel q (specialize (K) P.center (full_open q)) = d.levelAct P q := by
  apply d.unique
  intro z x
  exact (d.apply_operate q (specialize (K) P.center (full_open q) z) x).trans
    (fixed_action (K) (full_open q) P.center S.rep S.smooth z
      (v := S.inc q x) (fun _ hg => S.fixed hg x)).symm

end
end ACSP.Picard.Sim.Ball.PullSystem.Descent
