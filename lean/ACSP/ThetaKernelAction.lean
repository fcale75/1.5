import ACSP.ThetaKernelExponent
import ACSP.ThetaEndomorphisms

/-! # The exponent of a connected finite kernel and the action over a test ring -/
namespace ACSP.Inversion
open Module TensorProduct Algebra.TensorProduct
noncomputable section
variable {k R D : Type} [Field k] [CharP k 2] [CommRing R] [Algebra k R]
    [CommRing D] [Algebra k D]


namespace FiniteKernel

open scoped Classical
def exponent (k R : Type) [Field k] [CommRing R] [Algebra k R] [FiniteDimensional k R] : ℕ :=
  Nat.find (exists_bound k R)

variable [FiniteDimensional k R]

omit [CharP k 2] in
theorem bound :
    2 ≤ exponent k R ∧ (Ideal.jacobson (⊥ : Ideal R))^(2^exponent k R) = ⊥ :=
  Nat.find_spec (exists_bound k R)

end FiniteKernel

namespace ThetaExtension
variable {T K O : Type} [Group T] [Group K] [Ring O]

/-- The kernel over D is represented by R. Addition is induced by Δ.
The action on the ambient points comes from the endomorphism ring. -/
structure SchemeAction (Δ : R →ₐ[k] (R ⊗[k] R)) (E : ThetaExtension D T K) (g : Oˣ) where
  points : Type
  [group : AddCommGroup points]
  ev : O →+* AddMonoid.End points
  coord : K ≃ (R →ₐ[k] D)
  point : (R →ₐ[k] D) ↪ points
  add : ∀ f h, point ((productMap f h).comp Δ) = point f + point h
  act : T →* T
  fix : ∀ r, act (E.scalar r) = E.scalar r
  over : ∀ x, point (coord (E.q (act x))) = ev g.val (point (coord (E.q x)))

attribute [instance] SchemeAction.group
variable {Δ : R →ₐ[k] (R ⊗[k] R)} {E : ThetaExtension D T K} {g : Oˣ}
    [FiniteDimensional k R] [IsAlgClosed k]

def SchemeAction.automorphism (a : SchemeAction Δ E g) (only : Subsingleton (R →ₐ[k] k)) :
    E.Automorphism (FiniteKernel.exponent k R) g where
  points := a.points
  ev := a.ev
  ι := a.coord.toEmbedding.trans a.point
  kill x := FiniteKernel.killed a.point Δ a.add only _
    (FiniteKernel.bound (k := k) (R := R)).2 (a.coord x)
  act := a.act
  fix := a.fix
  over := a.over

end ThetaExtension

end
end ACSP.Inversion
