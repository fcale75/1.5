import ACSP.AlbertContraction
import ACSP.WeightBasis

/-! # The rotation acts by Laurent polynomials on all matrix entries -/
namespace ACSP.Cayley.Double
open Matrix Hermitian Detection Topology
open scoped Matrix Matrix.Norms.Elementwise
noncomputable section
open Detection.WeightGroups hiding weights
variable {K : Type} [NontriviallyNormedField K]


theorem regular_rotA : (fun u : Kˣ => rotA u) ∈ regular K := by
  have h := (regular K).mul_mem ((regular K).add_mem (power 1) (power (-1))) (constant (2:K)⁻¹)
  simpa only [rotA,div_eq_mul_inv,zpow_one,zpow_neg,Pi.mul_def,Pi.add_def] using h

theorem regular_rotB (r : K) : (fun u : Kˣ => rotB r u) ∈ regular K := by
  have h := (regular K).mul_mem ((regular K).sub_mem (power 1) (power (-1))) (constant (2*r)⁻¹)
  simpa only [rotB,div_eq_mul_inv,zpow_one,zpow_neg,Pi.mul_def,Pi.sub_def] using h

theorem regular_rot (d : K) {b : Kˣ → K} (hb : b ∈ regular K) (i j : Fin 3) :
    (fun u => rot d (rotA u) (b u) i j) ∈ regular K := by
  fin_cases i <;> fin_cases j <;> simp only [rot,Fin.zero_eta,Fin.isValue,Fin.mk_one,
    Fin.reduceFinMk]
  all_goals first
    | exact constant _
    | exact regular_rotA
    | exact hb
    | exact (regular K).mul_mem (constant (-d)) hb

variable {O : Type} [NormedEntries O] [NormedSpace K O]

theorem scalar_expansion (a b : Kˣ → Mat K)
    (ha : ∀ i j, (fun u => a u i j) ∈ regular K)
    (hb : ∀ i j, (fun u => b u i j) ∈ regular K) (x : Mat O) :
    Expansion (fun u => scalarProduct (a u) (b u) x) := by
  have entry (i j : Fin 3) : Expansion (fun u => scalarProduct (a u) (b u) x i j) := by
    simp only [scalarProduct,Matrix.of_apply,Finset.smul_sum,smul_smul]
    apply Expansion.sum
    intro k
    apply Expansion.sum
    intro l
    exact Expansion.of_regular ((regular K).mul_mem (hb k j) (ha i l)) (x l k)
  have eq (u : Kˣ) : scalarProduct (a u) (b u) x = ∑ i, ∑ j,
      Matrix.singleLinearMap K i j (scalarProduct (a u) (b u) x i j) :=
    Matrix.matrix_eq_sum_single _
  rw [funext eq]
  exact Expansion.sum _ _ fun i => Expansion.sum _ _ fun j =>
    (entry i j).linear (Matrix.singleLinearMap K i j)

end
end ACSP.Cayley.Double
