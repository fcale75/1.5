import ACSP.PrincipalCofinality

/-! # The smooth action on the full limit agrees with right translation at every level -/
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

def rep : G →* D.Limit ≃ₗ[k] D.Limit where
  toFun a := (D.equivalence.symm.trans (D.restriction.rep a)).trans D.equivalence
  map_one' := by
    ext x
    simp
  map_mul' a b := by
    ext x
    simp

theorem intertwine (a : G) (x : D.restriction.Limit) :
    D.toFull (D.restriction.rep a x) = D.rep a (D.toFull x) := by
  change D.equivalence _ =
    D.equivalence (D.restriction.rep a (D.equivalence.symm (D.equivalence x)))
  rw [D.equivalence.symm_apply_apply]

theorem act_on_principal {q n : ℕ} {a : G} (h : Admits n q a) (x : A (K q)) :
    D.rep a (D.inc (K q) x) = D.inc (K n) (D.restriction.pull h x) := by
  rw [← D.on_inc,← D.intertwine,← D.on_inc]
  exact congrArg D.toFull (D.restriction.apply_inc h x)

theorem translation {U V : LocalLevel t I} {a : G} (h : U.allows V a) (x : A V) :
    D.rep a (D.inc V x) = D.inc U (D.pull h x) := by
  obtain ⟨q,j⟩ := V.cofinal.exists
  obtain ⟨n,l,r⟩ := (U.cofinal.and (Admits.deep q a)).exists
  have s : (K n).allows (K q) a := r
  have p : (K n).allows V a := fun g hg => h g ((show (K n).group ≤ U.group from l) hg)
  rw [← D.inc_res j,← D.inc_res l,D.act_on_principal r]
  apply congrArg (D.inc (K n))
  exact (D.comp (LocalLevel.refine j) s p (mul_one a) x).trans
    (D.comp h (LocalLevel.refine l) p (one_mul a) x).symm

theorem smooth : Smooth D.rep := by
  intro x
  obtain ⟨U,y,rfl⟩ := Module.DirectLimit.exists_of x
  apply smooth_of_fixed (μ := D.rep) (U := U.group) U.property.1
  intro a ha
  have h : U.allows U a := fun _ hg =>
    U.group.mul_mem (U.group.mul_mem (U.group.inv_mem ha) hg) ha
  exact (D.translation h y).trans (congrArg (D.inc U) (D.fix h ha y))

end LocalTower

end
end ACSP.Picard.Sim.Ball
