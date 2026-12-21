import ACSP.PrincipalLevelSpectrum

/-! # Vanishing at the central ideal of a principal series constituent

A central operator outside the ideal kills the given cohomology class
but acts nontrivially on the fixed vector. Pulling its finite sum to
one common cover gives the required relation. -/
namespace ACSP.Picard.Sim.Ball
open Singular Labels CosetInduction Filter
noncomputable section
variable {Γ I X D k : Type} [Group Γ] [MulAction Γ X] [TopologicalSpace D]
    [MulAction Γ D] [Field k] {t : ℕ} [Fact t.Prime] {τ : Γ →* GroupAt ℚ_[t] I}
    {q n : ℕ}
local notation "G" => GroupAt ℚ_[t] I


namespace Copies
variable {Z : Type} [TopologicalSpace Z]

set_option maxHeartbeats 2300000
open LocalInertia Weil Generation FiniteComparison PullSystem.Descent ClassSet
attribute [local instance] PrincipalLevelSpectrum.ringZ
variable [T2Space D] [LocallyCompactSpace D] [ContinuousConstSMul Γ D]
    [∀ j, ProperlyDiscontinuousSMul Γ (Copies τ X D j)]
    [∀ j, IsCancelSMul Γ (Copies τ X D j)]
local notation "R" j => Subring.center (HeckeFunction (fullLevel t I j) k)
local notation "V" j => H1 (Base τ X D j) k

def centralLocalized (j : ℕ) (n : Ideal (R j)) [n.IsMaximal] : Prop :=
  ∃ ρ : (R j) →+* Module.End k (V j),
    (∀ z, ρ z = singularHecke (τ := τ) (X := X) (D := D) z.val) ∧
      (letI : Module (R j) (V j) := Module.compHom _ ρ
       Subsingleton (LocalizedModule n.primeCompl (V j)))

theorem centralLocalized.kill {a : Ideal (R q)} [a.IsMaximal]
    (h : centralLocalized (τ := τ) (X := X) (D := D) q a) (x : V q) :
    ∃ u : R q, u ∉ a ∧ singularHecke (τ := τ) (X := X) (D := D) u.val x = 0 := by
  obtain ⟨ρ,act,van⟩ := h
  let _ : Module (R q) (V q) := Module.compHom _ ρ
  obtain ⟨u,hu⟩ := (localization_zero_iff a.primeCompl (V q)).mp van x
  refine ⟨u.val,u.property,?_⟩
  rw [← act]
  exact hu

variable [Fintype I]

theorem singularHecke_separates {W : Type} [AddCommGroup W] [Module k W]
    (σ : G →* W ≃ₗ[k] W) {y : W} (fix : ∀ g ∈ fullLevel t I q, σ g y = y)
    (A : Induced σ (upper ℚ_[t] I) diag (K t I) y)
    (x : V q) (f : HeckeFunction (fullLevel t I q) k)
    (kill : singularHecke (τ := τ) (X := X) (D := D) f x = 0)
    (detect : evaluate σ fix f.weights ≠ 0) :
    (cohomology τ X D k).separates q x (A.f y) := by
  have deep : ∀ᶠ n in atTop, ∀ i : f.weights.support, Admits n q i.val.out :=
    eventually_all.mpr fun i => Admits.deep q i.val.out
  obtain ⟨j,le,h⟩ := ((eventually_ge_atTop q).and deep).exists
  have zero := singularHecke_pull (τ := τ) (X := X) (D := D) f le h x
  rw [kill,map_zero] at zero
  refine ⟨f.weights.support,inferInstance,fun i => i.val.out,fun i => f.weights i.val,
    j,h,zero.symm,?_⟩
  by_contra! van
  apply detect
  apply A.inj
  rw [finite_evaluation q σ fix f.weights,map_sum,map_zero]
  funext g
  simpa only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,A.equiv,Pi.zero_apply] using van g

variable (P : ∀ j, PrincipalLevelSpectrum t I k j)

def principalVanishing (τ : Γ →* GroupAt ℚ_[t] I) (X D : Type)
    [MulAction Γ X] [TopologicalSpace D] [MulAction Γ D] [T2Space D]
    [LocallyCompactSpace D] [ContinuousConstSMul Γ D]
    [∀ j, ProperlyDiscontinuousSMul Γ (Copies τ X D j)]
    [∀ j, IsCancelSMul Γ (Copies τ X D j)] : Prop :=
  ∀ η : Torus ℚ_[t] I →* kˣ, GenericRegular η → WeilRegular (torusParameter η⁻¹) →
    (Set.range (toralImage η⁻¹)).Finite →
    ∃ᶠ j in atTop, ∀ a : Ideal (R j), ∀ [_ha : a.IsMaximal],
      a.comap (P j).specialize = RingHom.ker ((P j).eval (torusParameter η⁻¹)) →
        centralLocalized (τ := τ) (X := X) (D := D) j a

theorem principalVanishing.separation [Nonempty I] [IsAlgClosed k]
    (F : Type) [Field F] [Finite F] [Algebra F k] [Algebra.IsAlgebraic F k]
    (tk : (t:k) ≠ 0) (van : principalVanishing P τ X D) :
    (cohomology τ X D k).separatesDistinct := by
  intro m χ lc dist
  apply Eventually.frequently
  filter_upwards with q
  intro x W _ _ σ sm irr y A eq fix
  subst χ
  let b := Units.mk0 (t:k) tk
  let η := normalized 1 (inverseHalf b) A.χ
  obtain ⟨gen,reg⟩ := normalized_parameter_regular b tk A.χ A.lc m dist
  obtain ⟨j,h,le⟩ := ((van η gen reg
    (finite_weil_torus F reg.smooth)).and_eventually (eventually_ge_atTop q)).exists
  have fixed : ∀ g ∈ fullLevel t I j, σ g y = y := fun g hg => fix g (full_anti le hg)
  obtain ⟨hn,same⟩ := (P j).contraction j σ F tk sm irr A fixed
  obtain ⟨u,hu,kill⟩ := (h _ same).kill ((cohomology τ X D k).res q j le x)
  apply earlier le
  exact singularHecke_separates σ fixed A _ u.val kill
    (fun zero => hu ((fixedIdeal_mem j σ fixed u).mpr zero))

end Copies
end
end ACSP.Picard.Sim.Ball
