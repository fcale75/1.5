import ACSP.ComplexHeckeLevel

/-! # Localization of the Hecke action on complex points

Define the action on the given spaces by the two maps and ordinary
transfer. The quotient calculation proves the ring laws, and the
resulting localization agrees with that on the ball quotient. -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular LocalLevel CosetInduction
noncomputable section
variable {I Γ R D k : Type} [Group Γ] [Group R] [TopologicalSpace D] [MulAction Γ D]
    [Field k] {t : ℕ} [Fact t.Prime] [Fintype I] {q : ℕ} {a : GroupAt ℚ_[t] I}
local notation "G" => GroupAt ℚ_[t] I
variable {δ : Γ →* R} {τ : Γ →* GroupAt ℚ_[t] I} {U : Subgroup R}
namespace ComplexLevel
attribute [local instance] ComplexLevel.topBase ComplexLevel.topMiddle
variable (T : ComplexLevel δ τ U D q)

local notation "H" => HeckeFunction (fullLevel t I q) k
local notation "Cen" => Subring.center (HeckeFunction (fullLevel t I q) k)
set_option maxHeartbeats 1400000

def weighted (h : ∀ a, FiniteCover (T.left a)) (f : H) : Module.End k (H1 T.base k) :=
  ∑ c ∈ f.doubleWeights.support, f.doubleWeights c • T.operatorAt k c.out (h c.out)

def localized (n : Ideal (Cen)) [n.IsMaximal] : Prop :=
  ∃ (h : ∀ a, FiniteCover (T.left a)) (ρ : (Cen) →+* Module.End k (H1 T.base k)),
    (∀ z, ρ z = T.weighted h z.val) ∧
    (letI := Module.compHom (H1 T.base k) ρ
     Subsingleton (LocalizedModule n.primeCompl (H1 T.base k)))

variable [MulAction Γ (R ⧸ U)] (act : ∀ γ r, γ • (QuotientGroup.mk r : R ⧸ U) =
    QuotientGroup.mk (δ γ * r))
local notation "B" => Base τ (R ⧸ U) D q
local notation "A" => Correspondence.Middle τ (R ⧸ U) D q
variable [T2Space D] [LocallyCompactSpace D] [ContinuousConstSMul Γ D]
    [∀ j, ProperlyDiscontinuousSMul Γ (Copies τ (R ⧸ U) D j)]
    [∀ j, IsCancelSMul Γ (Copies τ (R ⧸ U) D j)] [ContractibleSpace D]
    (tk : (t:k) ≠ 0)

local notation "φ" => pullEquiv (baseChart T act) k
local notation "ρ₀" => Correspondence.action (τ := τ) (X := R ⧸ U) (D := D) tk q

include tk in
theorem intertwine_weighted (h : ∀ a, FiniteCover (T.left a)) (f : H) (x : H1 T.base k) :
    (ρ₀) f ((φ) x) = (φ) (T.weighted h f x) := by
  rw [Correspondence.action_formula,Correspondence.weighted,weighted,LinearMap.sum_apply,
    LinearMap.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,T.intertwine act]

def representation (tk : (t:k) ≠ 0) : (H) →+* Module.End k (H1 T.base k) where
  toFun := T.weighted (T.finite_left act)
  map_one' := by
    apply LinearMap.ext
    intro x
    apply (φ).injective
    rw [← T.intertwine_weighted act tk,map_one]
    rfl
  map_mul' f g := by
    apply LinearMap.ext
    intro x
    apply (φ).injective
    rw [Module.End.mul_apply,← T.intertwine_weighted act tk,← T.intertwine_weighted act tk,
      ← T.intertwine_weighted act tk,map_mul]
    rfl
  map_zero' := by
    apply LinearMap.ext
    intro x
    apply (φ).injective
    rw [← T.intertwine_weighted act tk,map_zero]
    simp
  map_add' f g := by
    apply LinearMap.ext
    intro x
    apply (φ).injective
    rw [LinearMap.add_apply,map_add,← T.intertwine_weighted act tk,
      ← T.intertwine_weighted act tk,← T.intertwine_weighted act tk,map_add]
    rfl

include tk act in
theorem localized_iff (n : Ideal (Cen)) [n.IsMaximal] :
    T.localized n ↔
      Correspondence.localized (τ := τ) (X := R ⧸ U) (D := D) tk q n := by
  let σ := (ρ₀).comp (Subring.center _).subtype
  let _ := Module.compHom (H1 (B) k) σ
  constructor
  · rintro ⟨h,ρ,formula,van⟩
    let _ := Module.compHom (H1 T.base k) ρ
    apply (localization_zero_iff n.primeCompl (H1 (B) k)).mpr
    intro y
    obtain ⟨x,rfl⟩ := (φ).surjective y
    obtain ⟨u,hu⟩ := (localization_zero_iff n.primeCompl (H1 T.base k)).mp van x
    refine ⟨u,?_⟩
    change ρ u.val x = 0 at hu
    change (ρ₀) u.val.val ((φ) x) = 0
    rw [T.intertwine_weighted act tk h,← formula,hu,map_zero]
  intro van
  let ρ := (T.representation act tk).comp (Subring.center _).subtype
  let _ := Module.compHom (H1 T.base k) ρ
  refine ⟨T.finite_left act,ρ,fun _ => rfl,?_⟩
  apply (localization_zero_iff n.primeCompl (H1 T.base k)).mpr
  intro x
  obtain ⟨u,hu⟩ := (localization_zero_iff n.primeCompl (H1 (B) k)).mp van ((φ) x)
  refine ⟨u,(φ).injective ?_⟩
  change (φ) (T.weighted (T.finite_left act) u.val.val x) = (φ) 0
  rw [← T.intertwine_weighted act tk,map_zero]
  exact hu

include tk act in
theorem localized_independent (T' : ComplexLevel δ τ U D q) (n : Ideal (Cen)) [n.IsMaximal] :
    T.localized n ↔ T'.localized n :=
  (T.localized_iff act tk n).trans (T'.localized_iff act tk n).symm

end ComplexLevel
end
end ACSP.Picard.Sim.Ball.DoubleCosets
