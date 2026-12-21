import ACSP.CofinalLocalization
import ACSP.SupportTowerVanishing
import ACSP.FullTowerFixed

/-! # Localizing the principal invariants before passing to the tower

No injectivity of the maps between the levels and no comparison of
their Hecke actions with the center are needed for this step. -/
namespace ACSP.Picard.Sim.Ball.LocalTower
open LocalInertia
noncomputable section
variable {I F k : Type} [Field F] [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
attribute [local instance] InductionSupport.ringZ InductionSupport.algZ
variable {A : LocalLevel t I → Type} [∀ U, AddCommGroup (A U)] [∀ U, Module k (A U)]
    (M : LocalTower t I k A) (P : InductionSupport t I k)


open Filter LocalLevel
open scoped Classical
local notation "towerZ" => Module.compHom M.Limit (P.center.act M.rep M.smooth)

def principalVectors (n : ℕ) : letI : Module P.Z M.Limit := towerZ
    Submodule P.Z M.Limit := by
  letI : Module P.Z M.Limit := towerZ
  exact {
    carrier := {v | ∀ g ∈ fullLevel t I n, M.rep g v = v}
    zero_mem' := fun _ _ => map_zero _
    add_mem' := fun ha hb g hg => by rw [map_add,ha g hg,hb g hg]
    smul_mem' := fun z v hv g hg => by
      change M.rep g (P.center.act M.rep M.smooth z v) = P.center.act M.rep M.smooth z v
      rw [P.center.commutes M.rep M.smooth z g v,hv g hg] }

theorem principalVectors_cover (v : M.Limit) :
    letI : Module P.Z M.Limit := towerZ
    ∀ᶠ n in atTop, v ∈ M.principalVectors P n := by
  let _ : Module P.Z M.Limit := towerZ
  obtain ⟨U,b,rfl⟩ := Module.DirectLimit.exists_of v
  filter_upwards [U.cofinal] with n hn
  intro g hg
  have h : g ∈ U.group := (show (LocalLevel.principal t I n).group ≤ U.group from hn) hg
  have allowed : U.allows U g := fun _ hu =>
    U.group.mul_mem (U.group.mul_mem (U.group.inv_mem h) hu) h
  exact (M.translation allowed b).trans (congrArg (M.inc U) (M.fix allowed h b))

theorem localize_principal_iff (S : Submonoid P.Z) :
    letI : Module P.Z M.Limit := towerZ
    Subsingleton (LocalizedModule S M.Limit) ↔
      ∃ᶠ n in atTop, Subsingleton (LocalizedModule S (M.principalVectors P n)) := by
  let _ : Module P.Z M.Limit := towerZ
  exact localization_cofinal_iff S (M.principalVectors P) (M.principalVectors_cover P)

def principalVanishing : Prop :=
  let _ : Module P.Z M.Limit := Module.compHom M.Limit (P.center.act M.rep M.smooth)
  ∀ φ : weil t →* GroupAt k I, IsLocallyConstant φ → (Set.range φ).Finite →
    semisimpleParameter φ → (∃ w : weil t, w.val.2 = 1 ∧ φ w ≠ 1) →
    (∃ η : Torus ℚ_[t] I →* kˣ, GenericRegular η ∧ φ = toralImage η) →
    ∀ m : Ideal P.Z, ∀ [_hm : m.IsMaximal], m = RingHom.ker (P.eval φ).toRingHom →
      ∃ᶠ n in atTop, Subsingleton (LocalizedModule m.primeCompl (M.principalVectors P n))


theorem principalVanishing_iff : M.principalVanishing P ↔ M.supportVanishing P := by
  constructor
  · intro h φ lc fin ss ram tor m hm e
    exact (M.localize_principal_iff P m.primeCompl).mpr (h φ lc fin ss ram tor m e)
  intro h φ lc fin ss ram tor m hm e
  exact (M.localize_principal_iff P m.primeCompl).mp (h φ lc fin ss ram tor m e)

end
end ACSP.Picard.Sim.Ball.LocalTower
