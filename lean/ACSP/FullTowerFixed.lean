import ACSP.FullTowerVanishing
import ACSP.LocalizedFixedVectors

/-! # Localization of the principal invariants in the full tower -/
namespace ACSP.Picard.Sim.Ball.LocalTower
open Filter Topology LocalLevel
open scoped Classical
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {A : LocalLevel t I → Type} [∀ U, AddCommGroup (A U)] [∀ U, Module k (A U)]
    (D : LocalTower t I k A) (P : SpectralData t I k)
attribute [local instance] SpectralData.ringZ
local notation "K" => LocalLevel.principal t I
local notation "G" => GroupAt ℚ_[t] I

theorem principal_invariants (d : D.restriction.Descent) (q : ℕ) (x : D.Limit) :
    x ∈ (D.inc (K q)).range ↔ ∀ g ∈ fullLevel t I q, D.rep g x = x := by
  constructor
  · rintro ⟨u,rfl⟩ g hg
    rw [← D.on_inc,← D.intertwine]
    exact congrArg D.toFull (D.restriction.fixed hg u)
  intro hx
  obtain ⟨y,rfl⟩ := D.surjective x
  obtain ⟨u,hu⟩ := d.fixed q y (fun g hg =>
    D.injective ((D.intertwine g y).trans (hx g hg)))
  exact ⟨u,(D.on_inc q u).symm.trans (congrArg D.toFull hu)⟩

section
local notation "towerZ" => Module.compHom D.Limit (P.center.act D.rep D.smooth)

def principalAction (q : ℕ) (g : fullLevel t I q) : letI : Module P.Z D.Limit := towerZ
    Module.End P.Z D.Limit := by
  letI : Module P.Z D.Limit := towerZ
  exact {
    toFun := D.rep g.val
    map_add' := map_add _
    map_smul' z x := P.center.commutes D.rep D.smooth z g.val x }

def principalInclusion (d : D.restriction.Descent) (q : ℕ) :
    letI : Module P.Z D.Limit := towerZ
    letI : Module P.Z (A (K q)) := Module.compHom (A (K q)) (d.levelAct P q)
    A (K q) →ₗ[P.Z] D.Limit := by
  letI : Module P.Z D.Limit := towerZ
  letI : Module P.Z (A (K q)) := Module.compHom (A (K q)) (d.levelAct P q)
  refine { toFun := D.inc (K q), map_add' := map_add _, map_smul' := ?_ }
  intro z x
  change D.inc (K q) (d.levelAct P q z x) = P.center.act D.rep D.smooth z (D.inc (K q) x)
  rw [← D.on_inc,← D.on_inc,d.inc_act]
  exact P.center.natural _ _ D.restriction.smooth D.smooth D.toFull D.intertwine z _

def localizedInvariants (d : D.restriction.Descent) (q : ℕ) (θ : P.Z →+* k) :
    letI : Module P.Z D.Limit := towerZ
    letI : Module P.Z (A (K q)) := Module.compHom (A (K q)) (d.levelAct P q)
    LocalizationAt θ (A (K q)) ≃ₗ[P.Z]
      localizedFixed (denominators θ) (D.principalAction P q) := by
  letI : Module P.Z D.Limit := towerZ
  letI : Module P.Z (A (K q)) := Module.compHom (A (K q)) (d.levelAct P q)
  apply fixedLocalization (denominators θ) (D.principalInclusion P d q) (D.principalAction P q)
  · intro x y h
    apply d.inj q
    apply D.injective
    rw [D.on_inc,D.on_inc]
    exact h
  · intro x
    have : CompactSpace (fullLevel t I q) := full_compact q
    have lc : IsLocallyConstant (fun g : fullLevel t I q => D.rep g.val x) :=
      (D.smooth x).comp_continuous continuous_subtype_val
    exact lc.range_finite
  intro x
  change x ∈ (D.inc (K q)).range ↔ ∀ g : fullLevel t I q, D.rep g.val x = x
  rw [D.principal_invariants d]
  exact ⟨fun h g => h _ g.property,fun h g hg => h ⟨g,hg⟩⟩

end
end
end ACSP.Picard.Sim.Ball.LocalTower
