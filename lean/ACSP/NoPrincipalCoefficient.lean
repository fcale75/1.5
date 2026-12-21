import ACSP.FiniteCoefficientTest
import ACSP.PrincipalHecke

/-! # Separation and coefficients of smooth representations

A functional on an invariant subspace extends linearly to the
ambient space. Consequently separation passes to every smooth
subrepresentation, in particular to the image of the cocycles.
-/
namespace ACSP.Picard.Sim.Ball
open Filter Weil Generation
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime]
    {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V)
local notation "G" => GroupAt ℚ_[t] I
local notation "T" => Torus ℚ_[t] I

def NoCoefficient (χ : (T) →* kˣ) : Prop :=
  ∀ {X : Type} [AddCommGroup X] [Module k X] (σ : G →* X ≃ₗ[k] X), Smooth σ →
    (∀ Y, Stable σ Y → Y ≠ ⊥ → Y = ⊤) →
    ∀ y (A : Induced σ (upper ℚ_[t] I) diag (K t I) y), A.χ = χ →
    ∀ (v : V) (L : V →ₗ[k] k), ¬ ∀ g, L (ρ g v) = A.f y g

theorem restrict_noCoefficient {χ : (T) →* kˣ} (h : NoCoefficient ρ χ)
    {τ : GroupAt ℚ_[t] I →* W ≃ₗ[k] W} (f : W →ₗ[k] V) (inj : Function.Injective f)
    (eq : ∀ g x, f (τ g x) = ρ g (f x)) : NoCoefficient τ χ := by
  intro X _ _ σ sm irr y A e w L coeff
  let u := LinearEquiv.ofInjective f inj
  obtain ⟨M,hM⟩ := (L.comp u.symm.toLinearMap).exists_extend
  apply h σ sm irr y A e (f w) M
  intro g
  rw [← eq,← coeff]
  have p := DFunLike.congr_fun hM (u (τ g w))
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,u.symm_apply_apply] at p
  exact p

theorem noCoefficient_excludes {χ : (T) →* kˣ} (h : NoCoefficient ρ χ) (sm : Smooth ρ)
    (v : V) (Q : SimpleQuotient ρ v)
    (A : Induced Q.σ (upper ℚ_[t] I) diag (K t I) (Q.N.mkQ (generator ρ v))) :
    A.χ ≠ χ := by
  intro e
  let l := (LinearMap.proj (R := k) (φ := fun _ : G => k) 1).comp (A.f.comp Q.N.mkQ)
  obtain ⟨L,hL⟩ := l.exists_extend
  apply h Q.σ (Q.smooth sm) Q.irreducible _ A e v L
  intro g
  let x : cyclic ρ v := ⟨ρ g v,orbit_stable ρ v g _ (generator ρ v).property⟩
  have r : L (ρ g v) = A.f (Q.N.mkQ x) 1 := DFunLike.congr_fun hL x
  rw [r,show Q.N.mkQ x = Q.σ g (Q.N.mkQ (generator ρ v)) from (Q.act g (generator ρ v)).symm,
    A.equiv,one_mul]

variable [Fintype I] {B : ℕ → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    (S : PullSystem t I k B)

theorem coefficient_iff (χ : (T) →* kˣ) :
    S.separationAt χ ↔ NoCoefficient S.rep χ := by
  constructor
  · intro sep X _ _ σ sm irr y A e v L coeff
    obtain ⟨m,x,hx⟩ := Module.DirectLimit.exists_of v
    obtain ⟨r,hy⟩ := has_level σ sm y
    obtain ⟨q,H,le,ge⟩ := (sep.and_eventually
      ((eventually_ge_atTop m).and (eventually_ge_atTop r))).exists
    have fix : ∀ g ∈ fullLevel t I q, σ g y = y := fun g hg => hy g (full_anti ge hg)
    have z := H (S.res m q le x) σ sm irr y A e fix
    apply (S.not_separated_iff _ _).mpr _ z
    exact ⟨L,by rw [S.inc_res,show S.inc m x = v from hx]; exact coeff⟩
  intro h
  apply Eventually.frequently
  apply Eventually.of_forall
  intro q x X _ _ σ sm irr y A e _
  by_contra bad
  obtain ⟨L,hl⟩ := (S.not_separated_iff _ _).mp bad
  exact h σ sm irr y A e _ L hl

end
end ACSP.Picard.Sim.Ball
