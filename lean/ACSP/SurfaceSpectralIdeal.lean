import ACSP.SpectralCorrespondence

/-! # Passage from the spectral ideal to the Hecke ideals over it -/
namespace ACSP.Picard.Sim.Ball
open CosetInduction Filter
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {q n : ℕ} {g : GroupAt ℚ_[t] I}
local notation "G" => GroupAt ℚ_[t] I
local notation "K" q => fullLevel t I q
local notation "P" q => LocalLevel.principal t I q
open PullSystem.Descent LocalLevel
local notation "L" q:max g:max => LocalLevel.intersection q g
local notation "dc" q:max g:max => DoubleCoset.mk (fullLevel t I q) (fullLevel t I q) g
variable {A : LocalLevel t I → Type} [∀ U, AddCommGroup (A U)] [∀ U, Module k (A U)]
    {T : LocalTower t I k A}
open LocalInertia Weil Generation FiniteComparison
attribute [local instance] WildTraceCenter.ringZ ParabolicCenter.ringZ
set_option maxHeartbeats 1800000

namespace LevelTrace
variable (tr : LevelTrace T) (spec : ParabolicCenter t I k)
    (d : T.restriction.Descent)

def surfaceVanishing : Prop :=
  ∀ r : weil t →* Torus k I, WeilRegular r → (Set.range (diag.comp r)).Finite →
    (RingHom.ker (spec.eval (diag.comp r))).IsMaximal →
    ∃ᶠ q in atTop, tr.localizedH1 spec q (spec.eval (diag.comp r))

theorem surfaceVanishing.above (tk : (t:k) ≠ 0) (h : tr.surfaceVanishing spec) :
    d.convolutionVanishing spec := by
  intro r reg fin max
  apply (h r reg fin max).mono
  intro q van
  apply (d.above_center_iff spec q _).mpr
  exact d.above_of_localized spec.center _ q ((tr.localizedH1_iff spec d tk q _).mp van)

theorem surfaceVanishing_iff (tk : (t:k) ≠ 0) (F : Type) [Field F] [Finite F]
    [Algebra F k] [Algebra.IsAlgebraic F k]
    (finite : ∀ᶠ q in atTop, FiniteDimensional k (A (P q))) :
    tr.surfaceVanishing spec ↔ d.convolutionVanishing spec := by
  refine ⟨surfaceVanishing.above tr spec d tk,?_⟩
  intro van r reg fin max
  apply ((van r reg fin max).and_eventually finite).mono
  rintro q ⟨hq,dim⟩
  apply (tr.localizedH1_iff spec d tk q _).mpr
  apply (d.localized_iff_above spec.center _ q F).mpr
  exact (d.above_center_iff spec q _).mp hq

end LevelTrace
end
end ACSP.Picard.Sim.Ball
