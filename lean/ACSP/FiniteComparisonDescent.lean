import ACSP.NeatFiniteComparison

/-! # Descent through an isomorphism of finite-level cohomology systems -/
namespace ACSP.Picard.Sim.Ball
open Filter Topology
open scoped Classical
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {A : ℕ → Type} [∀ q, AddCommGroup (A q)] [∀ q, Module k (A q)]
    {S : PullSystem t I k A}
local notation "G" => GroupAt ℚ_[t] I

namespace FiniteComparison
variable {B : ℕ → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    {T : PullSystem t I k B} (f : FiniteComparison S T)

def limitMap : S.Limit →ₗ[k] T.Limit :=
  Module.DirectLimit.lift k ℕ _ S.res
    (fun q => (T.inc q).comp (f.map q (full_neat_pro q))) (by
      intro q n h x
      rw [LinearMap.comp_apply,LinearMap.comp_apply,PullSystem.res,
        f.natural (Admits.refine h) _ (full_neat_pro q)]
      exact T.inc_res h _)

theorem limitMap_inc (q : ℕ) (x : A q) :
    f.limitMap (S.inc q x) = T.inc q (f.map q (full_neat_pro q) x) := by
  unfold limitMap
  conv_lhs => arg 2; unfold PullSystem.inc
  rw [Module.DirectLimit.lift_of]
  rfl

theorem limitMap_action (g : G) (x : S.Limit) :
    f.limitMap (S.rep g x) = T.rep g (f.limitMap x) := by
  obtain ⟨q,y,rfl⟩ := Module.DirectLimit.exists_of x
  obtain ⟨n,h⟩ := (Admits.deep q g).exists
  change f.limitMap (S.action g (S.inc q y)) = T.action g (f.limitMap (S.inc q y))
  rw [S.apply_inc h,f.limitMap_inc,f.limitMap_inc,T.apply_inc h,
    f.natural h _ (full_neat_pro q)]

theorem limitMap_injective (d : S.Descent) : Function.Injective f.limitMap := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨q,y,rfl⟩ := Module.DirectLimit.exists_of x
  change f.limitMap (S.inc q y) = 0 → S.inc q y = 0
  rw [f.limitMap_inc]
  intro h
  have e := f.detect d q (full_neat_pro q) (h.trans (map_zero _).symm)
  rw [e,map_zero]

include f in
theorem descent (d : S.Descent) (onto : ∀ q, Function.Surjective (f.map q (full_neat_pro q))) :
    T.Descent := by
  constructor
  · intro q x y e
    obtain ⟨x,rfl⟩ := onto q x
    obtain ⟨y,rfl⟩ := onto q y
    exact congrArg _ (f.detect d q (full_neat_pro q) e)
  intro n x hx
  obtain ⟨q,y,rfl⟩ := Module.DirectLimit.exists_of x
  obtain ⟨y,rfl⟩ := onto q y
  have fix (g : G) (hg : g ∈ fullLevel t I n) : S.rep g (S.inc q y) = S.inc q y := by
    apply f.limitMap_injective d
    rw [f.limitMap_action,f.limitMap_inc]
    exact hx g hg
  obtain ⟨u,hu⟩ := d.fixed _ _ fix
  refine ⟨f.map n (full_neat_pro n) u,?_⟩
  exact (f.limitMap_inc n u).symm.trans ((congrArg f.limitMap hu).trans (f.limitMap_inc q y))

end FiniteComparison
end
end ACSP.Picard.Sim.Ball
