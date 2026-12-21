import ACSP.ThetaEntries
import ACSP.ThetaScalar
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Irreducibility and commutation on the initial coherent space

A linear functional on the coordinate algebra applied to the universal
matrix gives a coefficient operator. These give every endomorphism.
-/
namespace ACSP.Inversion.ThetaMatrix
open TensorProduct Module
noncomputable section

variable {k R I V : Type} [Field k] [CommRing R] [Algebra k R] [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module k V] {M N : Matrix I I R} {e : R ⊗[k] R}

def coefficients [Nonempty I] (b : Basis I k V) (h : Relation M e) (inv : M * N = 1)
    (perfect : Function.Surjective (fun f : R →ₗ[k] k => contract f e))
    (rr : Fintype.card I ^ 2 = finrank k R) : IrreducibleOperators k V where
  finite := Module.Finite.of_basis b
  operators := {T | ∃ f : R →ₗ[k] k, M.map f = LinearMap.toMatrixAlgEquiv b T}
  irreducible E ne stable := by
    obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one k nz
    apply Submodule.eq_top_iff'.mpr
    intro y
    have hy := stable (l.smulRight y) (full h inv perfect rr _) x hx
    rwa [LinearMap.smulRight_apply, hl, one_smul] at hy

omit [DecidableEq I] in
theorem commute_map {A : Matrix I I k}
    (h : Commute (A.map (algebraMap k R)) M) (f : R →ₗ[k] k) :
    Commute A (M.map f) := by
  show A * M.map f = M.map f * A
  ext i j
  have eq := congrArg (fun B : Matrix I I R => f (B i j)) h.eq
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum] at eq ⊢
  have left (x : k) (r : R) : f (algebraMap k R x * r) = x * f r := by
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  have right (x : k) (r : R) : f (r * algebraMap k R x) = f r * x := by
    rw [mul_comm, left, mul_comm]
  simp only [left, right] at eq
  exact eq

theorem commute [Nonempty I] (b : Basis I k V) (h : Relation M e) (inv : M * N = 1)
    (perfect : Function.Surjective (fun f : R →ₗ[k] k => contract f e))
    (rr : Fintype.card I ^ 2 = finrank k R) (g : Module.End k V)
    (hg : Commute ((LinearMap.toMatrixAlgEquiv b g).map (algebraMap k R)) M)
    (T : Module.End k V) (ht : T ∈ (coefficients b h inv perfect rr).operators) :
    Commute g T := by
  obtain ⟨f,hf⟩ := ht
  show g * T = T * g
  apply (LinearMap.toMatrixAlgEquiv b).injective
  rw [map_mul, map_mul, ← hf]
  exact (commute_map hg f).eq

end
end ACSP.Inversion.ThetaMatrix
