import ACSP.UniversalTheta
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The entries of the universal theta matrix span the coordinate algebra

Let M be the action of the universal lift and e the commutator pairing.
Conjugation of the second copy by the first multiplies it by e. Contract
the first factor against a linear functional. Perfectness permits every
multiplier in R, so the span of the entries is an ideal. Invertibility
of M puts 1 in this ideal. Riemann–Roch then makes the entries a basis.
-/
namespace ACSP.Inversion.ThetaMatrix
open TensorProduct Module
open Algebra.TensorProduct (includeLeft includeRight)
noncomputable section

variable {k R I : Type} [Field k] [CommRing R] [Algebra k R]

theorem contract_mul (f : R →ₗ[k] k) (a : R ⊗[k] R) (x : R) :
    contract f (a * (1 ⊗ₜ[k] x)) = contract f a * x := by
  induction a using TensorProduct.inductionOn with
  | tmul y z => rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      contract_tmul, contract_tmul, smul_mul_assoc]
  | add a b ha hb => rw [add_mul, map_add, ha, hb, map_add, add_mul]

def entries (M : Matrix I I R) : I × I → R := fun p => M p.1 p.2

variable [Fintype I] [DecidableEq I] {M N : Matrix I I R} {e : R ⊗[k] R}

/-- The two copies of the matrix are the actions of the pullbacks
of the same lift along the two projections. -/
def Relation (M : Matrix I I R) (e : R ⊗[k] R) : Prop :=
  let X : Matrix I I (R ⊗[k] R) := M.map (includeLeft : R →ₐ[k] R ⊗[k] R)
  let Y : Matrix I I (R ⊗[k] R) := M.map (includeRight : R →ₐ[k] R ⊗[k] R)
  X * Y = e • (Y * X)

theorem conjugate (h : Relation M e) (inv : M * N = 1) :
    M.map (includeLeft : R →ₐ[k] R ⊗[k] R) * M.map (includeRight : R →ₐ[k] R ⊗[k] R) *
      N.map (includeLeft : R →ₐ[k] R ⊗[k] R) = e • M.map (includeRight : R →ₐ[k] R ⊗[k] R) := by
  let i : R →ₐ[k] R ⊗[k] R := includeLeft
  have unit : M.map i * N.map i = 1 := by rw [← Matrix.map_mul, inv, Matrix.map_one _ (map_zero i) (map_one i)]
  unfold Relation at h
  dsimp only at h
  rw [h, smul_mul_assoc, mul_assoc, unit, mul_one]

theorem multiples (h : Relation M e) (inv : M * N = 1)
    (perfect : Function.Surjective (fun f : R →ₗ[k] k => contract f e))
    (r : R) (i j : I) : r * M i j ∈ Submodule.span k (Set.range (entries M)) := by
  obtain ⟨f,rfl⟩ := perfect r
  have eq := congrArg (fun A : Matrix I I (R ⊗[k] R) => A i j) (conjugate h inv).symm
  dsimp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Algebra.TensorProduct.includeRight_apply] at eq
  rw [← contract_mul, eq, Matrix.mul_apply, map_sum]
  apply Submodule.sum_mem
  intro a _
  rw [Matrix.mul_apply, Finset.sum_mul, map_sum]
  apply Submodule.sum_mem
  intro b _
  simp only [Matrix.map_apply, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one, contract_tmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(b,a), rfl⟩)

theorem span [Nonempty I] (h : Relation M e) (inv : M * N = 1)
    (perfect : Function.Surjective (fun f : R →ₗ[k] k => contract f e)) :
    ⊤ ≤ Submodule.span k (Set.range (entries M)) := by
  intro r _
  let i : I := Classical.arbitrary I
  have eq : ∑ j, M i j * N j i = 1 := by rw [← Matrix.mul_apply, inv, Matrix.one_apply_eq]
  rw [← mul_one r, ← eq, Finset.mul_sum]
  apply Submodule.sum_mem
  intro j _
  rw [mul_comm (M i j), ← mul_assoc]
  exact multiples h inv perfect _ _ _

theorem full [Nonempty I] (h : Relation M e) (inv : M * N = 1)
    (perfect : Function.Surjective (fun f : R →ₗ[k] k => contract f e))
    (rr : Fintype.card I ^ 2 = finrank k R) (A : Matrix I I k) :
    ∃ f : R →ₗ[k] k, M.map f = A := by
  have card : Fintype.card (I × I) = finrank k R := by rw [Fintype.card_prod, ← sq, rr]
  let b := basisOfTopLeSpanOfCardEqFinrank (entries M) (span h inv perfect) card
  refine ⟨b.constr k (entries A), ?_⟩
  ext i j
  change b.constr k (entries A) (entries M (i,j)) = entries A (i,j)
  have hb : ⇑b = entries M := coe_basisOfTopLeSpanOfCardEqFinrank _ _ _
  rw [← hb, Basis.constr_basis]

end
end ACSP.Inversion.ThetaMatrix
