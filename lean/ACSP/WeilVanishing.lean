import ACSP.LocalWeilArtin
import ACSP.QuotientVanishing

/-! # The spectral input on the tower with the explicit local parameter -/
namespace ACSP.Picard.Sim
open Ball LocalInertia
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Finite I]
    {A : ℕ → Type} [∀ n, AddCommGroup (A n)] [∀ n, Module k (A n)]


def unramifiedTwist (t : ℕ) [Fact t.Prime] (u : kˣ) : weil t →* kˣ where
  toFun w := u ^ w.val.2.toAdd
  map_one' := zpow_zero _
  map_mul' _ _ := zpow_add _ _ _

theorem unramified_smooth (u : kˣ) : IsLocallyConstant (unramifiedTwist t u) :=
  (IsLocallyConstant.of_discrete (fun n : Multiplicative ℤ => u ^ n.toAdd)).comp_continuous
    (continuous_snd.comp continuous_subtype_val)

def splitParameter (ν : I → Fin 3 → kˣ) : ToralParameter k I t (weilWild t) where
  artin := artin t
  continuous := artin_continuous
  wild := artin_wild
  twist _ i j := unramifiedTwist t (ν i j)
  smooth _ _ i j := unramified_smooth (ν i j)
  same := by
    intro _ _ i j w hw
    have e : w.val.2 = 1 := hw.2
    change (ν i j) ^ w.val.2.toAdd = (ν i 0) ^ w.val.2.toAdd
    rw [e]
    simp

/-- The spectral action, compatibility with principal series and
generic vanishing in degree one. The only normalization choices for
the torus characters here are unramified. -/
structure SplitVanishing (S : PullSystem t I k A) where
  Z : Type
  [ringZ : CommRing Z]
  center : SmoothCenter (GroupAt ℚ_[t] I) k Z
  ν : I → Fin 3 → kˣ
  θ : (Torus ℚ_[t] I →* kˣ) → Z →+* k
  principal : center.PrincipalSeries (upper ℚ_[t] I) diag (K t I) θ
  vanishing :
    letI : Module Z S.Limit := Module.compHom S.Limit (center.act S.rep S.smooth)
    ∀ ξ : Torus ℚ_[t] I →* kˣ, IsLocallyConstant ξ →
      RamifiedGeneric (fun _ => weilWild t) ((splitParameter ν).characters ξ) →
      Subsingleton (LocalizationAt (θ ξ) S.Limit)

attribute [local instance] SplitVanishing.ringZ

def SplitVanishing.input {S : PullSystem t I k A} (v : SplitVanishing S) : VanishingAt S where
  W := weil t
  Z := v.Z
  ringZ := v.ringZ
  N := weilWild t
  normal := weil_normal
  cp := weil_compact
  wild := weil_powers
  hl := {
    center := v.center
    parameter := splitParameter v.ν
    θ := v.θ
    principal := v.principal
    vanishing := v.vanishing }

end
end ACSP.Picard.Sim
