import ACSP.FiniteComparisonDescent
import ACSP.PrimeDoubleQuotient

/-! # Transferring localization through comparison before scalar extension

Only injectivity at neat principal levels and compatibility with pullback
are needed. Refinement in either tower may have a kernel.
-/
namespace ACSP.Picard.Sim.Ball
open Filter
open scoped TensorProduct
noncomputable section
variable {I F k : Type} [Field F] [Field k] [Algebra F k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {A B : ℕ → Type} [∀ q, AddCommGroup (A q)] [∀ q, Module F (A q)]
    [∀ q, AddCommGroup (B q)] [∀ q, Module F (B q)]
    {S : PullSystem t I F A} {T : PullSystem t I F B}

theorem FiniteComparison.limit_injective (f : FiniteComparison S T) :
    Function.Injective f.limitMap := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨q,y,rfl⟩ := Module.DirectLimit.exists_of x
  change f.limitMap (S.inc q y) = 0 → S.inc q y = 0
  rw [f.limitMap_inc]
  intro h
  obtain ⟨n,le,e⟩ := (T.inc_zero _ h).exists
  have res : S.res q n le y = 0 := f.injective n (full_neat_pro n)
    ((f.natural (Admits.refine le) (full_neat_pro n) (full_neat_pro q) y).trans
      (e.trans (map_zero _).symm))
  rw [← S.inc_res le,res,map_zero]

def FiniteComparison.scalar (k : Type) [Field k] [Algebra F k] (f : FiniteComparison S T) :
    FiniteComparison (S.extend k) (T.extend k) where
  map q h := (f.map q h).baseChange k
  injective q h := baseChange_embedding k _ (f.injective q h)
  natural := by
    intro n q a h hn hq x
    change (f.map n hn).baseChange k ((S.pull h).baseChange k x) =
      (T.pull h).baseChange k ((f.map q hq).baseChange k x)
    induction x using TensorProduct.inductionOn with
    | tmul r y => simp only [LinearMap.baseChange_tmul,f.natural h hn hq]
    | add _ _ ih ij => rw [map_add,map_add,map_add,map_add,ih,ij]

namespace LocalTower
variable {C D : LocalLevel t I → Type} [∀ U, AddCommGroup (C U)] [∀ U, Module k (C U)]
    [∀ U, AddCommGroup (D U)] [∀ U, Module k (D U)]
    {M : LocalTower t I k C} {N : LocalTower t I k D}
attribute [local instance] SpectralData.ringZ

theorem transfer_localization (P : SpectralData t I k)
    (f : FiniteComparison M.restriction N.restriction) (van : N.vanishes P) :
    M.vanishes P := by
  let _ : Module P.Z M.Limit := Module.compHom M.Limit (P.center.act M.rep M.smooth)
  let _ : Module P.Z N.restriction.Limit := Module.compHom N.restriction.Limit
    (P.center.act N.restriction.rep N.restriction.smooth)
  let j := f.limitMap.comp M.equivalence.symm.toLinearMap
  have eq (g : GroupAt ℚ_[t] I) (x : M.Limit) : j (M.rep g x) = N.restriction.rep g (j x) := by
    change f.limitMap (M.equivalence.symm
      (M.equivalence (M.restriction.rep g (M.equivalence.symm x)))) = _
    rw [LinearEquiv.symm_apply_apply, f.limitMap_action]
    rfl
  let u : M.Limit →ₗ[P.Z] N.restriction.Limit := {
    toFun := j
    map_add' := map_add j
    map_smul' := P.center.natural _ _ M.smooth N.restriction.smooth j eq }
  intro η gen wild
  exact localized_injection (P.eval (toralImage η)) u
    (f.limit_injective.comp M.equivalence.symm.injective)
    (N.restrict_vanishing P van η gen wild)

end LocalTower
end
end ACSP.Picard.Sim.Ball
