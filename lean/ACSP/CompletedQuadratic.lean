import ACSP.CompletedRows

/-! # The quadratic algebra in the completed quaternion algebra at a split prime -/
namespace ACSP.Hermitian.QuaternionModel.Place
open NumberField IsDedekindDomain Auxiliary Topology Matrix Module SplitUnitary Sp
open scoped Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] {B : QuaternionModel F D} {p : ℕ} [Fact p.Prime] (x : Place B ℚ_[p])
local notation "Kv" => x.prime.adicCompletion F
local notation "ι" => algebraMap F (x.prime.adicCompletion F)
local notation "C" => B.localModel ι
local notation "E" => QuadraticAlgebra (Kv) (ι B.a) 0

theorem root_field : x.r ^ 2 = x.field.toRingHom (C).a :=
  x.root.trans (x.field_apply B.a).symm

/-- The two evaluations at the roots of the defining polynomial. -/
def quadraticPair : E ≃+* ℚ_[p] × ℚ_[p] where
  toFun := (C).extendQuad x.field.toRingHom x.root_field
  map_add' := map_add _
  map_mul' := map_mul _
  invFun y := ⟨x.field.symm ((y.1 + y.2) / 2), x.field.symm ((y.1 - y.2) / (2*x.r))⟩
  left_inv y := by
    apply QuadraticAlgebra.ext <;> apply x.field.injective <;>
      simp [extendQuad]
    field_simp [x.nr]
    ring
  right_inv y := by
    apply Prod.ext <;> simp [extendQuad] <;> field_simp [x.nr] <;> ring

theorem quadratic_diagonal (z : E) :
    x.changeField ((C).quad z) = diagonalEmbedding x.δ (x.quadraticPair z) := by
  apply x.δ.injective
  rw [diagonalEmbedding_apply]
  have h : (C).quad z = ⟨z.re,z.im,0,0⟩ := (C).quad_apply z
  rw [h]
  change realization x.r (x.changeField _) = _
  simp [changeField,realization,diagonalPair]
  exact ⟨rfl,rfl⟩

end
end ACSP.Hermitian.QuaternionModel.Place
