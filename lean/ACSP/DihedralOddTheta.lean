import ACSP.DihedralOddLifts
import ACSP.ThetaOrbit

/-! # Operators of the finite theta group at the auxiliary prime -/
namespace ACSP.Arithmetic.Dihedral
open Inversion
noncomputable section
variable {k V Γ : Type} [Field k] [AddCommGroup V] [Module k V] [Group Γ]
variable {p : ℕ} {T M : Type} [Group T] [AddCommGroup M]

structure OddTheta (p : ℕ) (k V T M : Type) [Field k] [AddCommGroup V] [Module k V]
    [Group T] [AddCommGroup M] where
  E : ThetaExtension k T (Multiplicative M)
  S : E.Symmetry
  odd : Odd p
  torsion : ∀ x : M, p • x = 0
  θ : T →* V ≃ₗ[k] V
  scalar : ∀ a w, θ (E.scalar a) w = a.val • w

namespace OddTheta
variable (D : OddTheta p k V T M)

include D in
theorem kill (x : Multiplicative M) : x^p = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow,D.torsion]
  rfl

variable [IsAlgClosed k]

def lift (x : M) := D.S.oddLift D.odd D.kill (.ofAdd x)
def W (x : M) := D.θ (D.lift x)

theorem over (x : M) : D.E.q (D.lift x) = .ofAdd x :=
  (D.S.odd_spec D.odd D.kill _).1

theorem zero : D.lift 0 = 1 :=
  (D.S.odd_eq D.odd D.kill (map_one D.E.q) (by rw [map_one,inv_one]) (one_pow _)).symm

theorem difference (x y : M) : ∃ a, D.lift x * D.lift y = D.E.scalar a * D.lift (x+y) :=
  D.E.compare (by rw [map_mul,D.over,D.over,D.over]; rfl)

def factor (x y : M) : kˣ := (D.difference x y).choose

theorem law : Theta.Law D.factor D.W where
  zero w := by rw [W,D.zero,map_one]; rfl
  mul x y w := by
    rw [W,W,W,← LinearEquiv.mul_apply,← map_mul,(D.difference x y).choose_spec,
      map_mul,LinearEquiv.mul_apply,D.scalar]
    rfl

/-- The map of theta groups attached to an automorphism of the polarized variety. -/
structure LiftOver (D : OddTheta p k V T M) (g : V ≃ₗ[k] V) (u : M → M) where
  act : T →* T
  equiv : ∀ x, D.S.s (act x) = act (D.S.s x)
  proj : ∀ x, D.E.q (act x) = .ofAdd (u (D.E.q x).toAdd)
  conjugate : ∀ x v, g (D.θ x v) = D.θ (act x) (g v)

theorem transport {g : V ≃ₗ[k] V} {u : M → M} (f : D.LiftOver g u) (x : M) (v : V) :
    g (D.W x v) = D.W (u x) (g v) := by
  have h : f.act (D.lift x) = D.lift (u x) :=
    D.S.odd_transport D.odd D.kill f.act f.equiv fun z hz => by rw [f.proj,hz]; rfl
  rw [W,W,f.conjugate,h]

end OddTheta
end
end ACSP.Arithmetic.Dihedral
