import ACSP.HeckeCorrespondenceSum
import ACSP.ConvolutionVanishing
import ACSP.HeckeSpectralComparison

/-! # The spectral centre on ordinary degree one by correspondences -/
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

def spectralOperator (q : ℕ) (z : spec.Z) : Module.End k (A (P q)) :=
  tr.weighted q (convolutionCenterMap q spec.center z).val

theorem spectralOperator_eq (tk : (t:k) ≠ 0) (q : ℕ) (z : spec.Z) :
    tr.spectralOperator spec q z = d.specializeLevel q (centralOp spec.center q) z := by
  unfold spectralOperator
  rw [tr.weighted_eq d tk]
  let e := (HeckeFunction.centerEquiv :
      Subring.center (HeckeFunction (K q) k) ≃+* Subring.center (hecke (K q) k))
  have h : e (convolutionCenterMap q spec.center z) = heckeCenterMap q spec.center z :=
    e.apply_symm_apply _
  change d.heckeOp q (convolutionCenterMap q spec.center z).val.operator = _
  rw [← HeckeFunction.center_operator,h]
  rfl

/-- An ordinary cohomology module with the given correspondence action.
Only the localized module in degree one is used. -/
def localizedH1 (q : ℕ) (θ : spec.Z →+* k) : Prop :=
  ∃ ρ : spec.Z →+* Module.End k (A (P q)),
    (∀ z, ρ z = tr.spectralOperator spec q z) ∧
      (letI : Module spec.Z (A (P q)) := Module.compHom _ ρ
       Subsingleton (LocalizationAt θ (A (P q))))

theorem localizedH1_iff (tk : (t:k) ≠ 0) (q : ℕ) (θ : spec.Z →+* k) :
    tr.localizedH1 spec q θ ↔ d.localizedZero q (centralOp spec.center q) θ := by
  constructor
  · rintro ⟨ρ,act,h⟩
    have eq : ρ = d.specializeLevel q (centralOp spec.center q) :=
      RingHom.ext fun z => (act z).trans (tr.spectralOperator_eq spec d tk q z)
    subst ρ
    exact h
  intro h
  exact ⟨_,fun z => (tr.spectralOperator_eq spec d tk q z).symm,h⟩

end LevelTrace
end
end ACSP.Picard.Sim.Ball
