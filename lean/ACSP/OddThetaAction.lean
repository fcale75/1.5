import ACSP.SymmetricLifts
import ACSP.ThetaOrbit

/-!
# The action on one odd level

We view the cohomology at this level as its image in the limit.
The pullback of a lift lies over a specified point upstairs. Only
this relation, together with functoriality, is used to transport
the operators between levels.
-/
namespace ACSP.Inversion
noncomputable section

structure OddLevel (k Z : Type) [Field k] [AddCommGroup Z] [Module k Z] where
  space : Submodule k Z
  T : Type
  K : Type
  [groupT : Group T]
  [groupK : Group K]
  E : ThetaExtension k T K
  S : E.Symmetry
  ρ : T →* space ≃ₗ[k] space
  scalar : ∀ a z, ρ (E.scalar a) z = a.val • z

attribute [instance] OddLevel.groupT OddLevel.groupK

namespace OddLevel
variable {k Z : Type} [Field k] [AddCommGroup Z] [Module k Z] (D : OddLevel k Z)

/-- The equality gives the commutator on any two lifts. -/
def Pairing (x y : D.K) (a : kˣ) : Prop :=
  ∀ g h, D.E.q g = x → D.E.q h = y → g*h = D.E.scalar a * (h*g)

structure Pull (D D' : OddLevel k Z) (f : Z →ₗ[k] Z) where
  graph : ThetaExtension.Symmetry.Pullback D.S D'.S
  maps : ∀ z ∈ D.space, f z ∈ D'.space
  compatible : ∀ g h, (g,h) ∈ graph.graph → ∀ z : D.space,
    f (D.ρ g z) = (D'.ρ h ⟨f z, maps z z.property⟩).val

variable [IsAlgClosed k]

def op (x : D.K) : D.space ≃ₗ[k] D.space := D.ρ (D.S.lift x)

variable [CharP k 2]

theorem identity (z : D.space) : D.op 1 z = z := by
  rw [op, D.S.one, map_one]
  rfl

theorem law {x y : D.K} {a : kˣ} (h : D.Pairing x y (a^2)) (z : D.space) :
    D.op x (D.op y z) = a.val • D.op (x*y) z := by
  have e := D.S.law x y a (h _ _ (D.S.projects _) (D.S.projects _))
  rw [op, op, op, ← LinearEquiv.mul_apply, ← map_mul, e, map_mul,
    LinearEquiv.mul_apply, D.scalar]

omit [CharP k 2] in
theorem commute {x y : D.K} (h : D.Pairing x y 1) (z : D.space) :
    D.op x (D.op y z) = D.op y (D.op x z) := by
  have e := h _ _ (D.S.projects _) (D.S.projects _)
  rw [map_one, one_mul] at e
  rw [op, op, ← LinearEquiv.mul_apply, ← map_mul, e, map_mul, LinearEquiv.mul_apply]

theorem Pull.transport {D D' : OddLevel k Z} {f : Z →ₗ[k] Z} (P : D.Pull D' f)
    {x : D.K} {y : D'.K} (h : P.graph.Over x y) (z : D.space) :
    f (D.op x z) = (D'.op y ⟨f z,P.maps z z.property⟩).val :=
  P.compatible _ _ (P.graph.lifts h) _

end OddLevel
end
end ACSP.Inversion
