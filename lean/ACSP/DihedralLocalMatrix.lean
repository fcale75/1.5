import ACSP.LocalIsometryTopology

/-! # The conjugate transpose of the row action acts on columns -/
namespace ACSP.Arithmetic.LocalIsometry
open Hermitian Hermitian.QuaternionModel Module Topology Matrix
open scoped Matrix
noncomputable section
variable {K D I : Type} [Field K] [Ring D] [StarRing D] [Algebra K D]
    [Fintype I] [DecidableEq I] (B : QuaternionModel K D) (d : I → Kˣ)
local notation "V" => (I → D)
local notation "H" => B.hermitian d
local notation "G" => LocalIsometry B d
local notation "e" => Pi.basisFun D I

def columns : G →* Matrix I I D where
  toFun g := (Matrix.of (rows g))ᴴ
  map_one' := by
    ext i j
    change star ((e) j i) = _
    simp [Pi.basisFun_apply,Pi.single_apply,Matrix.one_apply,apply_ite star]
  map_mul' g h := by
    change (Matrix.of (rows (g*h)))ᴴ = (Matrix.of (rows g))ᴴ * (Matrix.of (rows h))ᴴ
    rw [← Matrix.conjTranspose_mul]
    congr 1
    ext i j
    exact rows_mul g h i j

theorem column_entry (g : G) (i j : I) : columns B d g i j = star (rows g j i) := rfl

variable [TopologicalSpace D] [IsTopologicalRing D] [ContinuousStar D] [T2Space D]

theorem columns_closed : IsClosedEmbedding (columns B d) := by
  let u : (I → I → D) ≃ₜ Matrix I I D :=
    { toFun := fun M => (Matrix.of M)ᴴ
      invFun := fun M => Mᴴ
      left_inv := fun M => Matrix.conjTranspose_conjTranspose (Matrix.of M)
      right_inv := fun M => Matrix.conjTranspose_conjTranspose M
      continuous_toFun := continuous_matrix fun i j => (continuous_apply_apply j i).star
      continuous_invFun := continuous_pi fun i => continuous_pi fun j =>
        (continuous_id.matrix_elem j i).star }
  exact u.isClosedEmbedding.comp (closed B d)

end
end ACSP.Arithmetic.LocalIsometry
