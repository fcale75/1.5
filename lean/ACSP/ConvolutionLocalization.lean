import ACSP.HeckeConvolutionAction
import ACSP.GeometricHeckeVanishing
import ACSP.SpectralLocalization

/-! # Localization at a maximal ideal of the convolution centre

The two centres act by the same operators. Transporting a denominator
therefore preserves the assertion that it kills a given class. -/
namespace ACSP.Picard.Sim.Ball.PullSystem.Descent
open CosetInduction Filter LocalInertia Weil Generation
noncomputable section
set_option maxHeartbeats 1400000
attribute [local instance] WildTraceCenter.ringZ ParabolicCenter.ringZ
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {B : ℕ → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    {S : PullSystem t I k B} (d : S.Descent) (P : ParabolicCenter t I k)
local notation "G" => GroupAt ℚ_[t] I
local notation "H" q => hecke (fullLevel t I q) k
local notation "R" q => Subring.center (H q)


local notation "D" q => Subring.center (HeckeFunction (fullLevel t I q) k)
local notation "E" q => (HeckeFunction.centerEquiv : (D q) ≃+* (R q))

variable {Z : Type} [CommRing Z]

def convolutionCenterMap (q : ℕ) (C : SmoothCenter (GroupAt ℚ_[t] I) k Z) : Z →+* D q :=
  (E q).symm.toRingHom.comp (heckeCenterMap q C)

theorem center_weights (q : ℕ) (C : SmoothCenter (GroupAt ℚ_[t] I) k Z) (z : Z) :
    (convolutionCenterMap q C z).val.weights = coefficients (fullLevel t I q) C (full_open q) z := by
  have e : (E q) (convolutionCenterMap q C z) = heckeCenterMap q C z :=
    (E q).apply_symm_apply _
  rw [← HeckeFunction.operator_origin,← HeckeFunction.center_operator,e]
  rfl

def convolutionZero (q : ℕ) (m : Ideal (D q)) [m.IsMaximal] : Prop :=
  letI : Module (D q) (B q) := Module.compHom (B q)
    ((d.convolutionAction q).comp (Subring.center _).subtype)
  Subsingleton (LocalizedModule m.primeCompl (B q))

theorem convolution_iff (q : ℕ) (m : Ideal (D q)) [m.IsMaximal]
    (n : Ideal (R q)) [n.IsMaximal] (same : m = n.comap (E q)) :
    d.convolutionZero q m ↔ d.vanishesAtIdeal q n := by
  let _ : Module (D q) (B q) := Module.compHom (B q)
    ((d.convolutionAction q).comp (Subring.center _).subtype)
  let _ : Module (R q) (B q) := Module.compHom (B q)
    (d.specializeLevel q (Subring.center (H q)).subtype)
  change Subsingleton (LocalizedModule m.primeCompl (B q)) ↔
    Subsingleton (LocalizedModule n.primeCompl (B q))
  rw [localization_zero_iff,localization_zero_iff]
  have mem (u : D q) : u ∉ m ↔ (E q) u ∉ n := by rw [same]; rfl
  constructor
  · intro h x
    obtain ⟨u,hu⟩ := h x
    exact ⟨⟨(E q) u.val,(mem u.val).mp u.property⟩,hu⟩
  intro h x
  obtain ⟨u,hu⟩ := h x
  obtain ⟨v,hv⟩ := (E q).surjective u.val
  have out : (E q) v ∉ n := hv.symm ▸ (show u.val ∉ n from u.property)
  refine ⟨⟨v,(mem v).mpr out⟩,?_⟩
  change d.heckeOp q ((E q) v).val x = 0
  rw [hv]
  exact hu

end
end ACSP.Picard.Sim.Ball.PullSystem.Descent
