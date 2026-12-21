import ACSP.ComplexSchemeTower

/-! # Étale pullbacks on compact levels and comparison with singular cohomology -/
namespace ACSP.Picard.ComplexGeometry
open AlgebraicGeometry CategoryTheory
open Singular Sim.Ball.DoubleCosets
open scoped ACSP.Picard.Etale
noncomputable section
local notation "S" => Spec (CommRingCat.of ℂ)
variable {H : Type} [Group H] [TopologicalSpace H]
    {ℓ : ℕ} [Fact ℓ.Prime]
set_option maxHeartbeats 1800000

attribute [local instance] SchemeTower.ft SchemeTower.qc SchemeTower.sep
namespace SchemeTower
variable (T : SchemeTower H)

variable (ℓ) in
def prime
    (s : ∀ K, Small.{0} (Etale.group ℓ 1 (T.space K).left)) : PrimeCohomology H ℓ := by
  letI := s
  let i (K : CompactLevel H) := Shrink.linearEquiv.{0} (ZMod ℓ) (Etale.group ℓ 1 (T.space K).left)
  refine {
    space := fun K => Shrink.{0} (Etale.group ℓ 1 (T.space K).left)
    pull := fun {J K a} h => (i J).symm.toLinearMap.comp
      ((Etale.pull ℓ 1 (T.shift h).left).comp (i K).toLinearMap)
    fix := ?_
    comp := ?_ }
  · intro K a h mem x
    change (i K).symm (Etale.pull ℓ 1 (T.shift h).left (i K x)) = x
    rw [T.fixed h mem,Over.id_left,Etale.identity,LinearEquiv.symm_apply_apply]
  intro L J K a b c h j p eq x
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,
    Etale.compose,← Over.comp_left,T.comp h j p eq]

def compare (u : PrimeArtin ℓ) (s : ∀ K, Small.{0} (Etale.group ℓ 1 (T.space K).left)) :
    ArtinComparison T.betti (T.prime ℓ s) := by
  letI := s
  let i (K : CompactLevel H) := Shrink.linearEquiv.{0} (ZMod ℓ) (Etale.group ℓ 1 (T.space K).left)
  refine {
    bound := ⊤
    finite := fun K _ => ?_
    compare := fun K _ => (i K).trans (u.compare (T.space K))
    natural := ?_ }
  · have := u.finite (T.space K)
    exact Finite.of_injective (i K) (i K).injective
  intro J K a h _ _ x
  change u.compare (T.space J) (i J ((i J).symm (Etale.pull ℓ 1 (T.shift h).left (i K x)))) =
    Singular.pullback (analyticMap (T.shift h)) (ZMod ℓ) (u.compare (T.space K) (i K x))
  rw [LinearEquiv.apply_symm_apply,u.natural]

end SchemeTower
end
end ACSP.Picard.ComplexGeometry
