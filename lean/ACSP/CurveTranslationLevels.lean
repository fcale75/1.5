import ACSP.CurveTranslationZeros

/-! # Compatibility of the elliptic commutators under multiplication by p

The two maps into level n+2 are pullback by [p] from level n
and taking the p-th tensor power from level n+1. Their effects on
scalars give eₙ(px,py) = p eₙ₊₁(x,y) in additive notation.
-/
namespace ACSP.Inversion.HamiltonCurve
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {p : ℕ}

structure CurveSections (k : Type) [Field k] [CharP k 2] (p : ℕ) where
  V : ℕ → Type
  [add : ∀ n, AddCommGroup (V n)]
  [module : ∀ n, Module k (V n)]
  level : ∀ n : ℕ, Translations k (V n) (p^n)
  finite : FiniteDimensional k (V 1)
  zeros : (level 1).Zeros
  power : ∀ n, V n → V (n+1)
  homogeneous : ∀ n (c : k) z, power n (c • z) = c^p • power n z
  power_ne : ∀ n, ∃ z, power n z ≠ 0
  tensor : ∀ (n : ℕ) x, p^n • x = 0 → ∃ a : kˣ, ∀ z,
    power n ((level n).op x z) = a.val • (level (n+1)).op x (power n z)
  pull : ∀ n, V n →ₗ[k] V (n+2)
  pull_ne : ∀ n, ∃ z, pull n z ≠ 0
  pullback : ∀ (n : ℕ) x, p^(n+1) • x = 0 → ∃ a : kˣ, ∀ z,
    pull n ((level n).op (p • x) z) = a.val • (level (n+2)).op x (pull n z)

attribute [instance] CurveSections.add CurveSections.module

namespace CurveSections
variable (D : CurveSections k p)

omit [CharP k 2] in
theorem down {x : Points k} {n : ℕ} (hx : p^(n+1) • x = 0) :
    p^n • (p • x) = 0 := by rwa [← mul_smul,← pow_succ]

omit [CharP k 2] in
theorem up {x : Points k} {n : ℕ} (hx : p^n • x = 0) :
    p^(n+1) • x = 0 := by rw [pow_succ',mul_smul,hx,smul_zero]

theorem transition {n : ℕ} {x y : Points k}
    (hx : p^(n+1) • x = 0) (hy : p^(n+1) • y = 0) :
    (D.level n).pair (p • x) (p • y) = p • (D.level (n+1)).pair x y := by
  have a := (D.level n).compare (D.level (n+2)) 1 (D.pull n)
    (fun c z => by rw [map_smul,pow_one]) (D.pull_ne n)
    (down hx) (down hy) (up hx) (up hy) (D.pullback n x hx) (D.pullback n y hy)
  rw [one_smul] at a
  exact a.symm.trans ((D.level (n+1)).compare _ p (D.power (n+1))
    (D.homogeneous _) (D.power_ne _) hx hy (up hx) (up hy)
    (D.tensor _ x hx) (D.tensor _ y hy))

variable [IsAlgClosed k]

theorem step (odd : Odd p) {n : ℕ} {x y : Points k}
    (hx : p^n • x = 0) (hy : p^(n+1) • y = 0) :
    (D.level n).pair x (p • y) = (D.level (n+1)).pair x y := by
  obtain ⟨u,hu⟩ := divide_odd odd x
  change p • u = x at hu
  subst x
  have h : p^(n+1) • u = 0 := by rw [pow_succ,mul_smul,hx]
  rw [D.transition h hy,(D.level (n+1)).multiple h hy]

theorem first [hp : Fact p.Prime] (odd : Odd p) :
    ∃ x y : Points k, p • x = 0 ∧ p • y = 0 ∧ (D.level 1).pair x y ≠ 0 := by
  have : Fact (p^1).Prime := ⟨by rw [pow_one]; exact hp.out⟩
  have := D.finite
  obtain ⟨x,y,hx,hy,e⟩ := (D.level 1).nontrivial_pair (odd.pow (n := 1)) D.zeros
  rw [pow_one] at hx hy
  exact ⟨x,y,hx,hy,e⟩

end CurveSections
end
end ACSP.Inversion.HamiltonCurve
