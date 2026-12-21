import ACSP.ComplexAwayChange

/-! # Localization at the spectral character on ordinary complex cohomology

State the vanishing at a single parameter without quantifying over ideals
of the Hecke algebra. The action, when needed, is built by transfer. -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular LocalLevel CosetInduction Topology Filter LocalInertia Weil Generation ClassSet
noncomputable section
variable {I Γ R S D k : Type} [Group Γ] [Group R] [Group S] [TopologicalSpace D]
    [MulAction Γ D] [Field k] {t : ℕ} [Fact t.Prime] {q : ℕ} {a : GroupAt ℚ_[t] I}
    {δ : Γ →* R} {ε : Γ →* S} {τ : Γ →* GroupAt ℚ_[t] I} {U : Subgroup R}
local notation "G" => GroupAt ℚ_[t] I
local notation "P" q => LocalLevel.principal t I q
local notation "J" q:max a:max => LocalLevel.intersection q a
variable [Fintype I]
open PullSystem.Descent
attribute [local instance] ParabolicCenter.ringZ ComplexLevel.topBase ComplexLevel.topMiddle
local notation "Z" j => Subring.center (HeckeFunction (fullLevel t I j) k)

variable (T : ComplexLevel δ τ U D q) (C : ParabolicCenter t I k)

def ComplexLevel.spectralZero (r : weil t →* Torus k I) : Prop :=
  ∀ h : ∀ g, FiniteCover (T.left g), ∀ x : H1 T.base k,
    ∃ z : C.Z, C.eval (Sim.diag.comp r) z ≠ 0 ∧
      T.weighted h (convolutionCenterMap q C.center z).val x = 0

variable [MulAction Γ (R ⧸ U)] (act : ∀ γ b, γ • (QuotientGroup.mk b : R ⧸ U) =
    QuotientGroup.mk (δ γ * b))
variable [T2Space D] [LocallyCompactSpace D] [ContinuousConstSMul Γ D]
    [∀ j, ProperlyDiscontinuousSMul Γ (Copies τ (R ⧸ U) D j)]
    [∀ j, IsCancelSMul Γ (Copies τ (R ⧸ U) D j)] [ContractibleSpace D]
    (tk : (t:k) ≠ 0)

def ComplexLevel.spectralAction (tk : (t:k) ≠ 0)
    (act : ∀ γ b, γ • (QuotientGroup.mk b : R ⧸ U) = QuotientGroup.mk (δ γ * b)) :
    C.Z →+* Module.End k (H1 T.base k) :=
  (T.representation act tk).comp
    ((Subring.center _).subtype.comp (convolutionCenterMap q C.center))

set_option maxHeartbeats 1400000 in
theorem ComplexLevel.spectralZero_iff (r : weil t →* Torus k I) :
    T.spectralZero C r ↔
      letI := Module.compHom (H1 T.base k) (T.spectralAction C tk act)
      Subsingleton (LocalizationAt (C.eval (Sim.diag.comp r)) (H1 T.base k)) := by
  let _ := Module.compHom (H1 T.base k) (T.spectralAction C tk act)
  refine Iff.trans ?_ (localization_zero_iff (denominators (C.eval (Sim.diag.comp r))) _).symm
  constructor
  · intro van x
    obtain ⟨z,hz,hx⟩ := van (T.finite_left act) x
    exact ⟨⟨z,hz⟩,hx⟩
  intro kill h x
  obtain ⟨z,hz⟩ := kill x
  exact ⟨z.val,z.property,hz⟩

set_option maxHeartbeats 1700000 in
include act tk in
theorem ComplexLevel.spectralZero.above {r : weil t →* Torus k I}
    (van : T.spectralZero C r) (n : Ideal (Z q)) [n.IsMaximal]
    (eq : n.comap (convolutionCenterMap q C.center) = RingHom.ker (C.eval (Sim.diag.comp r))) :
    T.localized n := by
  let ρ := (T.representation act tk).comp (Subring.center _).subtype
  exact ⟨T.finite_left act,ρ,fun _ => rfl,
    spectral_implies_above (convolutionCenterMap q C.center) ρ (T.spectralAction C tk act)
      (fun _ _ => rfl) _ ((T.spectralZero_iff C act tk r).mp van) n eq⟩

end
end ACSP.Picard.Sim.Ball.DoubleCosets
