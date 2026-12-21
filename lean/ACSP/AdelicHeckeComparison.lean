import ACSP.BettiHeckeOperators

/-! # From localization on complex points to the orbit diagram -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular LocalLevel CosetInduction Topology Filter LocalInertia Weil Generation ClassSet
noncomputable section
variable {Γ H R D I : Type} [Group Γ] [Group H] [TopologicalSpace H]
    [Group R] [TopologicalSpace R] [TopologicalSpace D] [MulAction Γ D]
    {t : ℕ} [Fact t.Prime]
local notation "G" => GroupAt ℚ_[t] I

attribute [local instance] BettiTower.top AdelicOrbit.top OrbitSpace.top
attribute [local instance] ParabolicCenter.ringZ ComplexLevel.topBase ComplexLevel.topMiddle
open PullSystem.Descent
variable {T : BettiTower H} {ι : Γ →* H} (u : Uniformizes T ι D)
variable (e : H ≃ₜ* R × GroupAt ℚ_[t] I) {δ : Γ →* R} {τ : Γ →* GroupAt ℚ_[t] I}
    (diag : ∀ γ, e (ι γ) = (δ.prod τ) γ)
    [IsTopologicalGroup R] [ContinuousConstSMul Γ D]

variable [IsTopologicalGroup H] [Fintype I] {k : Type} [Field k]
variable (C : ParabolicCenter t I k)

variable (U₀ : OpenSubgroup R) (cp : IsCompact (U₀ : Set R)) (q : ℕ)
local notation "P" => LocalLevel.principal t I q
local notation "K" => levelAt e U₀ cp (LocalLevel.principal t I q)
local notation "g" a:max => localElement e a
variable (small : (levelAt e U₀ cp (LocalLevel.principal t I q)).group ≤ u.bound.toSubgroup)

omit [IsTopologicalGroup H] [IsTopologicalGroup R] [ContinuousConstSMul Γ D] [Fintype I] in
theorem transfer_ext {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p p' s s' : C(X,Y)} (hp : p = p') (hs : s = s') (h : FiniteCover p)
    (h' : FiniteCover p') (k : Type) [Field k] :
    (h.trace k).comp (pullback s k) = (h'.trace k).comp (pullback s' k) := by
  subst p' s'
  rfl

set_option maxHeartbeats 1600000
theorem Uniformizes.spectral {r : weil t →* Torus k I}
    (van : T.localizedAt C (localElement e) (K) q r) :
    (OrbitSpace.diagram U₀.isOpen ((u.baseOrbit e U₀ cp q small).split e diag) (fun a => (u.middleOrbit e U₀ cp q small a).split e diag)).spectralZero C r := by
  intro h x
  have left (a : G) : (OrbitSpace.diagram U₀.isOpen ((u.baseOrbit e U₀ cp q small).split e diag) (fun a => (u.middleOrbit e U₀ cp q small a).split e diag)).left a = T.left (K) (g a) :=
    u.left_map e diag U₀ cp q small a
  have right (a : G) : (OrbitSpace.diagram U₀.isOpen ((u.baseOrbit e U₀ cp q small).split e diag) (fun a => (u.middleOrbit e U₀ cp q small a).split e diag)).right a = T.right (K) (g a) :=
    u.right_map e diag U₀ cp q small a
  have ht (a : G) : FiniteCover (T.left (K) (g a)) := (left a) ▸ h a
  obtain ⟨z,hz,kill⟩ := van.kills T C (localElement e) (K) q ht x
  refine ⟨z,hz,?_⟩
  let f := (convolutionCenterMap q C.center z).val
  have eq : (OrbitSpace.diagram U₀.isOpen ((u.baseOrbit e U₀ cp q small).split e diag) (fun a => (u.middleOrbit e U₀ cp q small a).split e diag)).weighted h f =
      ∑ c ∈ f.doubleWeights.support, f.doubleWeights c •
        ((ht c.out).trace k).comp (pullback (T.right (K) (g c.out)) k) := by
    unfold ComplexLevel.weighted
    apply Finset.sum_congr rfl
    intro c _
    exact congrArg (fun op : Module.End k (H1 (T.points (K)) k) => f.doubleWeights c • op)
      (transfer_ext (left c.out) (right c.out) (h c.out) (ht c.out) k)
  change (OrbitSpace.diagram U₀.isOpen ((u.baseOrbit e U₀ cp q small).split e diag) (fun a => (u.middleOrbit e U₀ cp q small a).split e diag)).weighted h f x = 0
  rw [eq]
  exact kill

end
end ACSP.Picard.Sim.Ball.DoubleCosets

