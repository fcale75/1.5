import ACSP.DihedralLocalRealization

/-! # Exact image of the column representation over a local field -/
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

def weights (X : Type) [Ring X] [Algebra K X] (d : I → Kˣ) : Matrix I I X :=
  Matrix.diagonal fun i => algebraMap K X (d i).val

theorem weights_entry (i j : I) :
    weights D d i j = (B.hermitian d).h ((e) i) ((e) j) := by
  rw [gram_eq]
  simp [weights,gramMatrix,Matrix.diagonal_apply,apply_ite (algebraMap K D)]

theorem column_pairing (N : Matrix I I D) (i j : I) :
    (Nᴴ * weights D d * N) i j = (B.hermitian d).h (Nᴴ i) (Nᴴ j) := by
  rw [Matrix.mul_apply]
  simp only [weights,Matrix.mul_diagonal,hermitian,conjTranspose_apply,star_star]

theorem columns_image (N : Matrix I I D) :
    N ∈ Set.range (columns B d) ↔ Nᴴ * weights D d * N = weights D d := by
  constructor
  · rintro ⟨g,rfl⟩
    ext i j
    rw [column_pairing B,weights_entry B,
      show (columns B d g)ᴴ = Matrix.of (rows g) from Matrix.conjTranspose_conjTranspose _]
    exact (model B d g).property _ _
  intro h
  have pair (i j : I) : (H).h (Nᴴ i) (Nᴴ j) = (H).h ((e) i) ((e) j) := by
    rw [← column_pairing B,h,weights_entry B]
  obtain ⟨g,hg⟩ := rows_of_pairings B d Nᴴ pair
  refine ⟨g,?_⟩
  change (Matrix.of (rows g))ᴴ = N
  rw [hg]
  exact Matrix.conjTranspose_conjTranspose _

end
end ACSP.Arithmetic.LocalIsometry
