import ACSP.WeightGroups
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Polynomial.Roots

/-! # A multiplicative grading of a finite dimensional algebra -/
namespace ACSP.Detection
open Module Filter Topology IsUltrametricDist
noncomputable section
variable {G K : Type} [Group G] [TopologicalSpace G] [NontriviallyNormedField K]
    {τ : Kˣ →* G}

namespace WeightGroups

variable {I V : Type} [NormedAddCommGroup V] [NormedSpace K V]

def reverse (τ : Kˣ →* G) : Kˣ →* G where
  toFun u := τ u⁻¹
  map_one' := by simp
  map_mul' u v := by rw [mul_inv,map_mul]

theorem reverse_le (τ : Kˣ →* G) : generated (reverse τ) ≤ generated τ := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨⟨x,a⟩,rfl⟩
  refine on_curve τ ⟨x.x,x.cont,x.zero,-x.weight,?_⟩ a
  intro b u
  simpa only [reverse,MonoidHom.coe_mk,OneHom.coe_mk,inv_inv,Units.val_inv_eq_inv_val,
    inv_zpow,zpow_neg] using x.scale b u⁻¹

structure Grading (τ : Kˣ →* G) (I V : Type) [NormedAddCommGroup V] [NormedSpace K V] where
  act : G →* V ≃ₗ[K] V
  inj : Function.Injective act
  top : IsInducing (fun g => fun v => act g v)
  mul : V →ₗ[K] V →ₗ[K] V
  preserve : ∀ g x y, act g (mul x y) = mul (act g x) (act g y)
  full : ∀ f : V ≃ₗ[K] V, (∀ x y, f (mul x y) = mul (f x) (f y)) → ∃ g, act g = f
  b : Basis I K V
  w : I → ℤ
  eigen : ∀ u i, act (τ u) (b i) = (u:K)^w i • b i

namespace Grading
variable (D : Grading τ I V)

def opposite : Grading (reverse τ) I V where
  act := D.act
  inj := D.inj
  top := D.top
  mul := D.mul
  preserve := D.preserve
  full := D.full
  b := D.b
  w i := -D.w i
  eigen u i := by
    change D.act (τ u⁻¹) (D.b i) = _
    rw [D.eigen,Units.val_inv_eq_inv_val,inv_zpow,zpow_neg]

def coord (i : I) := D.b.coord i

theorem coord_basis (i j : I) [Decidable (j = i)] :
    D.coord i (D.b j) = if j = i then 1 else 0 := D.b.repr_self_apply j i

theorem decompose [Fintype I] (x : V) :
    ∑ i, D.coord i x • D.b i = x := D.b.sum_repr x

theorem diagonal (u : Kˣ) (i : I) (x : V) :
    D.coord i (D.act (τ u) x) = (u:K)^D.w i * D.coord i x := by
  classical
  have e : (D.coord i).comp (D.act (τ u)).toLinearMap = (u:K)^D.w i • D.coord i := by
    apply D.b.ext
    intro j
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,D.eigen,map_smul,
      LinearMap.smul_apply,D.coord_basis]
    split
    · subst j; rfl
    simp
  exact LinearMap.congr_fun e x
end Grading
end WeightGroups
end
end ACSP.Detection
