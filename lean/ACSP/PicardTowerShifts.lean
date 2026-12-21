import ACSP.PicardLevelModels

/-! # Algebraic level maps from two elementary correspondences

One first changes the level by conjugation, then forgets level
structure. Checking the representatives on complex points gives
identity and composition on the schemes themselves. -/
namespace ACSP.Picard.ComplexGeometry
open AlgebraicGeometry CategoryTheory Sim.Ball.DoubleCosets Topology
noncomputable section
local notation "S" => Spec (CommRingCat.of ℂ)
variable {Γ H D : Type} [Group Γ] [Group H] [TopologicalSpace H]
    [TopologicalSpace D] [MulAction Γ D] {ι : Γ →* H}
set_option maxHeartbeats 1800000

namespace LevelModels
variable [IsTopologicalGroup H] (X : LevelModels ι D)
    {J K : CompactLevel H} {a : H}

def translated (J : CompactLevel H) (a : H) : CompactLevel H where
  group := J.group.comap (MulAut.conj a).toMonoidHom
  compact := ((Homeomorph.mulLeft a).trans
    (Homeomorph.mulRight a⁻¹)).isCompact_preimage.mpr J.compact
  opened := J.opened.preimage ((continuous_const.mul continuous_id).mul continuous_const)

theorem permits_iff : J.permits K a ↔ (translated J a).group ≤ K.group := by
  constructor
  · intro h g hg
    change a * g * a⁻¹ ∈ J.group at hg
    have mem := h _ hg
    rwa [show a⁻¹ * (a * g * a⁻¹) * a = g by group] at mem
  intro h g hg
  apply h
  change a * (a⁻¹ * g * a) * a⁻¹ ∈ J.group
  rwa [show a * (a⁻¹ * g * a) * a⁻¹ = g by group]

/-- The only algebraicity assertions used to construct the tower.
We require neither choices of maps nor coherence assumptions. -/
structure Algebraic : Prop where
  forget : ∀ J K : CompactLevel H, J.group ≤ K.group →
    ∃ f : X.space J ⟶ X.space K, X.realizes 1 f
  translate : ∀ (J : CompactLevel H) (a : H),
    ∃ f : X.space J ⟶ X.space (translated J a), X.realizes a f

variable {X} (h : X.Algebraic)
include h in
theorem algebraic_shift (p : J.permits K a) :
    ∃! f : X.space J ⟶ X.space K, X.realizes a f := by
  obtain ⟨u,hu⟩ := h.translate J a
  obtain ⟨v,hv⟩ := h.forget _ _ (permits_iff.mp p)
  have hvu := realizes.comp X hu hv
  rw [mul_one] at hvu
  exact ⟨_,hvu,fun _ hf => realizes.unique X hf hvu⟩

def Algebraic.shift (h : X.Algebraic) (p : J.permits K a) : X.space J ⟶ X.space K :=
  (algebraic_shift h p).exists.choose

theorem Algebraic.effect (h : X.Algebraic) (p : J.permits K a) :
    X.realizes a (h.shift p) := (algebraic_shift h p).exists.choose_spec

attribute [local instance] ft qc sep red

def Algebraic.tower (h : X.Algebraic) : SchemeTower H where
  space := X.space
  shift p := h.shift p
  fixed p mem := realizes.unique X (h.effect p) (X.realizes_identity _ mem)
  comp := by
    intro L J K a b c p q r eq
    subst c
    exact realizes.unique X (realizes.comp X (h.effect q) (h.effect p)) (h.effect r)

def Algebraic.uniformization (h : X.Algebraic) : Uniformizes h.tower.betti ι D where
  bound := ⊤
  chart K _ := X.chart K
  quotient K _ := X.quotient K
  fibers K _ := X.fibers K
  equivariant _ _ _ _ _ p x d := h.effect p x d

end LevelModels

end
end ACSP.Picard.ComplexGeometry
