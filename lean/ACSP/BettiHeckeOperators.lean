import ACSP.AdelicUniformization

/-! # Localization for the actual Hecke correspondences on complex points -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular LocalLevel CosetInduction Topology Filter LocalInertia Weil Generation ClassSet
noncomputable section
variable {Γ H R D I : Type} [Group Γ] [Group H] [TopologicalSpace H]
    [Group R] [TopologicalSpace R] [TopologicalSpace D] [MulAction Γ D]
    {t : ℕ} [Fact t.Prime]
local notation "G" => GroupAt ℚ_[t] I

attribute [local instance] BettiTower.top AdelicOrbit.top OrbitSpace.top
open PullSystem.Descent
attribute [local instance] ParabolicCenter.ringZ ComplexLevel.topBase ComplexLevel.topMiddle
variable [IsTopologicalGroup H] [Fintype I] {k : Type} [Field k]
    (T : BettiTower H) (C : ParabolicCenter t I k) (j : GroupAt ℚ_[t] I →* H)
    (K : CompactLevel H) (q : ℕ)
local notation "DC" => DoubleCoset.Quotient ((fullLevel t I q) : Set (GroupAt ℚ_[t] I)) (fullLevel t I q)
local notation "V" => H1 (T.points K) k
local notation "W" => Module.End k (H1 (T.points K) k)

/-- Specify the effect of one double coset on the given complex points.
The maps on the middle space are part of the tower. -/
def BettiTower.acts (A : ((DC) →₀ k) →ₗ[k] (W)) : Prop :=
  ∀ a : G, ∀ h : FiniteCover (T.left K (j a)),
    A (Finsupp.single (DoubleCoset.mk (fullLevel t I q) (fullLevel t I q) a) 1) =
      (h.trace k).comp (pullback (T.right K (j a)) k)

def BettiTower.localizedAt (r : weil t →* Torus k I) : Prop :=
  ∃ (A : ((DC) →₀ k) →ₗ[k] (W)) (ρ : C.Z →+* (W)),
    T.acts j K q A ∧
    (∀ z, ρ z = A (convolutionCenterMap q C.center z).val.doubleWeights) ∧
    (letI := Module.compHom (V) ρ
     Subsingleton (LocalizationAt (C.eval (Sim.diag.comp r)) (V)))

theorem linear_double_sum {L M : Type} [AddCommGroup M] [Module k M]
    (A : (L →₀ k) →ₗ[k] M) (f : L →₀ k) :
    A f = ∑ c ∈ f.support, f c • A (Finsupp.single c 1) := by
  conv_lhs => rw [← Finsupp.sum_single f,Finsupp.sum,map_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [← map_smul,Finsupp.smul_single,smul_eq_mul,mul_one]

omit [Fintype I] in
theorem BettiTower.acts.weighted {A : ((DC) →₀ k) →ₗ[k] (W)} (act : T.acts j K q A)
    (h : ∀ a : G, FiniteCover (T.left K (j a))) (f : (DC) →₀ k) :
    A f = ∑ c ∈ f.support, f c •
      ((h c.out).trace k).comp (pullback (T.right K (j c.out)) k) := by
  rw [linear_double_sum]
  apply Finset.sum_congr rfl
  intro c _
  have eq := act c.out (h c.out)
  rw [DoubleCoset.out_eq'] at eq
  rw [eq]

theorem BettiTower.localizedAt.kills {r : weil t →* Torus k I}
    (van : T.localizedAt C j K q r) (h : ∀ a : G, FiniteCover (T.left K (j a))) (x : V) :
    ∃ z : C.Z, C.eval (Sim.diag.comp r) z ≠ 0 ∧
      let f := (convolutionCenterMap q C.center z).val.doubleWeights
      (∑ c ∈ f.support, f c • ((h c.out).trace k).comp
        (pullback (T.right K (j c.out)) k)) x = 0 := by
  obtain ⟨A,ρ,act,compat,loc⟩ := van
  let _ := Module.compHom (V) ρ
  obtain ⟨z,hz⟩ := (localization_zero_iff (denominators (C.eval (Sim.diag.comp r))) (V)).mp loc x
  refine ⟨z.val,z.property,?_⟩
  change ρ z.val x = 0 at hz
  rw [compat,act.weighted T j K q h] at hz
  exact hz

end
end ACSP.Picard.Sim.Ball.DoubleCosets

