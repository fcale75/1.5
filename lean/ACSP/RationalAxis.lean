import ACSP.PlaneFrame

/-!
# Commutation in the arithmetic completion

The stabilizer of the last vector commutes with the norm-one
group on that line. Passing to a dense subgroup on the stabilizer
side suffices to prove commutation with its whole completion.
-/
namespace ACSP.Hermitian.QuaternionModel
open Topology
noncomputable section
variable {F D : Type} [Field F] [DivisionRing D] [Algebra F D] [StarRing D]
    (B : QuaternionModel F D) (d : Fin 3 → Fˣ)

def stabilizer : Subgroup (B.hermitian d).group :=
  (MulAction.stabilizer ((Fin 3 → D) ≃ₗ[D] (Fin 3 → D)) (basis D 2)).comap
    (B.hermitian d).group.subtype

theorem stabilizer_iff (g : (B.hermitian d).group) :
    g ∈ B.stabilizer d ↔ g.val (basis D 2) = basis D 2 := Iff.rfl

variable {E H : Type} [Group E] [Group H] [TopologicalSpace E] [IsTopologicalGroup E]
    [T2Space E] [TopologicalSpace H] (j : (B.hermitian d).group →* E)
    (φ : H →* E) (k : B.stabilizer d →* H)

theorem axis_completion (ct : Continuous φ) (dense : DenseRange k)
    (square : ∀ g, j g.val = φ (k g)) (u : unitary D) (a : H) :
    Commute (j (B.axis d 2 u)) (φ a) := by
  have cl : IsClosed {x : H | Commute (j (B.axis d 2 u)) (φ x)} :=
    isClosed_eq (continuous_const.mul ct) (ct.mul continuous_const)
  refine dense.induction_on a cl ?_
  intro g
  change Commute _ (φ (k g))
  rw [← square]
  exact (B.axis_commute d 2 u g.val g.property).map j

end
end ACSP.Hermitian.QuaternionModel
