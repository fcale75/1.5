import ACSP.HeckeIdealVanishing
import ACSP.SpectralLocalization

/-! # Comparing the two localizations on ordinary cohomology at the same level

Spectral vanishing implies vanishing at the Hecke ideals above the
parameter. The converse uses only finite dimension at this level and
algebraicity of the coefficients over a finite field. -/
namespace ACSP.Picard.Sim.Ball.PullSystem.Descent
open CosetInduction Filter LocalInertia Weil Generation
noncomputable section
set_option maxHeartbeats 1400000
attribute [local instance] WildTraceCenter.ringZ
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {B : ℕ → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    {S : PullSystem t I k B} (d : S.Descent) (spec : WildTraceCenter t I k)
local notation "G" => GroupAt ℚ_[t] I
local notation "H" q => hecke (fullLevel t I q) k
local notation "R" q => Subring.center (H q)


open FiniteComparison
variable {Z : Type} [CommRing Z] (C : SmoothCenter (GroupAt ℚ_[t] I) k Z)
    (θ : Z →+* k) (q : ℕ)

theorem above_of_localized
    (zero : d.localizedZero q (centralOp C q) θ)
    (n : Ideal (R q)) [n.IsMaximal] (eq : n.comap (heckeCenterMap q C) = RingHom.ker θ) :
    d.vanishesAtIdeal q n :=
  spectral_implies_above (heckeCenterMap q C) (d.specializeLevel q (Subring.center (H q)).subtype)
    (d.specializeLevel q (centralOp C q)) (fun _ _ => rfl) θ zero n eq

theorem above_of_finiteVanishing (van : spec.finiteVanishing d) : d.vanishesAbove spec := by
  intro r reg fin max
  exact (van r reg fin max).mono fun j h n _ e =>
    d.above_of_localized spec.center _ j h n e

variable (F : Type) [Field F] [Finite F] [Algebra F k] [Algebra.IsAlgebraic F k]

include F in
theorem localized_iff_above [FiniteDimensional k (B q)] :
    d.localizedZero q (centralOp C q) θ ↔
      ∀ n : Ideal (R q), ∀ [_hn : n.IsMaximal],
        n.comap (heckeCenterMap q C) = RingHom.ker θ → d.vanishesAtIdeal q n := by
  refine ⟨fun h n _ eq => d.above_of_localized C θ q h n eq,fun van => ?_⟩
  have : (RingHom.ker θ).IsMaximal := evaluation_maximal F θ
  apply spectral_of_above (heckeCenterMap q C) (d.specializeLevel q (Subring.center (H q)).subtype)
    (d.specializeLevel q (centralOp C q)) (fun _ _ => rfl) θ _ van
  intro z x
  obtain ⟨m,n,pos,h⟩ := repeat_powers F (d.specializeLevel q (centralOp C q) z)
  exact ⟨m,n,pos,DFunLike.congr_fun h x⟩

include F in
theorem vanishing_iff_above
    (fin : ∀ᶠ q in atTop, FiniteDimensional k (B q)) :
    spec.finiteVanishing d ↔ d.vanishesAbove spec := by
  refine ⟨d.above_of_finiteVanishing spec,fun h r reg im max => ?_⟩
  apply ((h r reg im max).and_eventually fin).mono
  intro q pair
  have : FiniteDimensional k (B q) := pair.2
  exact (d.localized_iff_above spec.center _ q F).mpr pair.1

end
end ACSP.Picard.Sim.Ball.PullSystem.Descent
