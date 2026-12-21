import ACSP.HeckeCorrespondenceSum
import ACSP.LocalizedDegreeOne
import ACSP.ConvolutionVanishing

/-! # Concentration for the geometric Hecke action implies localized vanishing -/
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
open LocalInertia Weil Generation
attribute [local instance] WildTraceCenter.ringZ ParabolicCenter.ringZ
set_option maxHeartbeats 1600000
local notation "Z" q => Subring.center (HeckeFunction (fullLevel t I q) k)

namespace LevelTrace
variable (tr : LevelTrace T)

abbrev degreeOne (q : ℕ) := MiddleCohomology (Z q) (A (P q))
    (fun z x => tr.weighted q z.val x)

def concentration (spec : ParabolicCenter t I k) : Prop :=
  ∃ C : ∀ q, tr.degreeOne q,
    ∀ r : weil t →* Torus k I, WeilRegular r → (Set.range (diag.comp r)).Finite →
      (RingHom.ker (spec.eval (diag.comp r))).IsMaximal →
      ∃ᶠ q in atTop, ∀ m : Ideal (Z q), ∀ [_hm : m.IsMaximal],
        m.comap (convolutionCenterMap q spec.center) = RingHom.ker (spec.eval (diag.comp r)) →
        (C q).vanishes m.primeCompl

theorem from_concentration (spec : ParabolicCenter t I k)
    (tk : (t:k) ≠ 0) (d : T.restriction.Descent) (h : tr.concentration spec) :
    d.convolutionVanishing spec := by
  obtain ⟨C,h⟩ := h
  intro r reg fin max
  apply (h r reg fin max).mono
  intro q a m hm e
  let _ : Module (Z q) (A (P q)) := Module.compHom _
      ((d.convolutionAction q).comp (Subring.center _).subtype)
  apply (localization_zero_iff m.primeCompl (A (P q))).mpr
  intro x
  obtain ⟨u,hu⟩ := (C q).kill m.primeCompl (a m e) x
  refine ⟨u,?_⟩
  change d.convolutionAction q u.val.val x = 0
  rw [← tr.weighted_eq d tk]
  exact hu

end LevelTrace
end
end ACSP.Picard.Sim.Ball
