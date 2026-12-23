import ACSP.HurwitzCubicMotion

/-! # Passing the two finite actions to the local representation

A lift of a finite element of order p need only have p-th power
acting trivially on the first level. It may have infinite order.
-/
namespace ACSP.Hurwitz.LevelSpace
open Module Module.End Words CubicDescent CentralRestriction FixedLine FiniteModel Sp Matrix
noncomputable section
variable {k G : Type} [Field k] [Group G] {N : Subgroup H} [N.Normal]
    {p : ℕ}
open Sp.Parameter.Depth
variable {L V : Type} [Group L] [AddCommGroup V] [Module k V]
    (R : Reduction N G) (ρ : L →* V ≃ₗ[k] V) (B : Submodule k V)

structure FirstEmbedding where
  f : Space k N →ₗ[k] V
  inj : Function.Injective f
  first : ∀ x, f x ∈ B
  T : V →ₗ[k] V
  commute : ∀ g x, T (ρ g x) = ρ g (T x)
  cubic : ∀ x, T (f x) = f (operator (R.full k) x)
  lift : ∀ g : G, ∃ a : L, ∀ x, ρ a (f x) = f (onLevel R k g x)

namespace FirstEmbedding
variable {R ρ B} (E : FirstEmbedding R ρ B)

theorem moved (unit : (p:k) ≠ 0) {t : k} (h : Moves R p t) :
    MovedEigenvector ρ E.T B t := by
  obtain ⟨g,x,e,s,m⟩ := h
  obtain ⟨a,r⟩ := E.lift g
  have eq (n : ℕ) : ρ (a^n) (E.f x) = E.f (onLevel R k (g^n) x) := by
    induction n with
    | zero => rw [pow_zero,pow_zero,map_one,map_one]; rfl
    | succ n ih =>
      rw [pow_succ',map_mul,LinearEquiv.mul_apply,ih,r,pow_succ',map_mul,LinearEquiv.mul_apply]
  refine ⟨E.f x,a,p,E.first x,by rw [r]; exact E.first _,?_,?_,unit,?_⟩
  · rw [E.cubic,s,map_smul]
  · rw [r]
    exact fun q => m (E.inj q)
  rw [eq,e,map_one]
  rfl

include E in
theorem two (unit : (p:k) ≠ 0) (h : CubicMotion R p k) : TwoOrbits ρ B := by
  obtain ⟨t,s,ne,u,w⟩ := h
  exact two_orbits ρ E.T E.commute ne (E.moved unit u) (E.moved unit w)

end FirstEmbedding

end
end ACSP.Hurwitz.LevelSpace
