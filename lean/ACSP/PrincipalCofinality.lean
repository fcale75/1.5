import ACSP.AllLocalLevels

/-! # Principal levels compute the direct limit over all compact open subgroups -/
namespace ACSP.Picard.Sim.Ball
open Filter Topology
open scoped Classical
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime]
local notation "G" => GroupAt ℚ_[t] I

namespace LocalTower
open LocalLevel
variable {A : LocalLevel t I → Type} [∀ U, AddCommGroup (A U)] [∀ U, Module k (A U)]
    (D : LocalTower t I k A) [Finite I]
local notation "K" => LocalLevel.principal t I

def res (U V : LocalLevel t I) (h : U ≤ V) : A U →ₗ[k] A V :=
  D.pull (LocalLevel.refine h)

instance system : DirectedSystem A (fun i j h => ⇑(D.res i j h)) where
  map_self _ x := D.fix _ (Subgroup.one_mem _) x
  map_map _ _ _ _ _ x := D.comp _ _ _ (one_mul _) x

abbrev Limit := Module.DirectLimit A D.res

def inc (U : LocalLevel t I) : A U →ₗ[k] D.Limit :=
  Module.DirectLimit.of k _ A D.res U

omit [Finite I] in
theorem inc_res {U V : LocalLevel t I} (h : U ≤ V) (x : A U) :
    D.inc V (D.res U V h x) = D.inc U x := Module.DirectLimit.of_f

def restriction : PullSystem t I k (fun q => A (K q)) where
  pull := fun {q n a} h => D.pull (U := K n) (V := K q) (a := a) h
  fix := fun {q a} h => D.fix (U := K q) (a := a) h
  comp := fun {q n m a b c} h j p => D.comp (U := K n) (V := K q) (W := K m)
    (a := a) (b := b) (c := c) h j p

def toFull : D.restriction.Limit →ₗ[k] D.Limit :=
  Module.DirectLimit.lift k ℕ _ D.restriction.res (fun q => D.inc (K q))
    (fun _ _ h x => D.inc_res (LocalLevel.mono h) x)

theorem on_inc (q : ℕ) (x : A (K q)) :
    D.toFull (D.restriction.inc q x) = D.inc (K q) x :=
  Module.DirectLimit.lift_of (fun n => D.inc (K n))
    (fun _ _ h y => D.inc_res (LocalLevel.mono h) y) x

theorem injective : Function.Injective D.toFull := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨q,y,rfl⟩ := Module.DirectLimit.exists_of x
  change D.toFull (D.restriction.inc q y) = 0 → D.restriction.inc q y = 0
  rw [D.on_inc]
  intro zero
  obtain ⟨U,h,e⟩ := Module.DirectLimit.of.zero_exact zero
  obtain ⟨n,j,le⟩ := (U.cofinal.and (eventually_ge_atTop q)).exists
  have kill : D.restriction.res q n le y = 0 :=
    (D.system.map_map h j y).symm.trans ((congrArg (D.res U (K n) j) e).trans (map_zero _))
  rw [← D.restriction.inc_res le,kill,map_zero]

theorem surjective : Function.Surjective D.toFull := by
  intro x
  obtain ⟨U,y,rfl⟩ := Module.DirectLimit.exists_of x
  obtain ⟨q,h⟩ := U.cofinal.exists
  exact ⟨D.restriction.inc q (D.res U (K q) h y),
    (D.on_inc q _).trans (D.inc_res h y)⟩

def equivalence : D.restriction.Limit ≃ₗ[k] D.Limit :=
  LinearEquiv.ofBijective D.toFull ⟨D.injective,D.surjective⟩

end LocalTower

end
end ACSP.Picard.Sim.Ball
