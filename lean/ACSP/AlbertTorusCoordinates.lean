import ACSP.AlbertSplitRotation

/-! # Reading both Laurent coordinates from the action on a single matrix -/
namespace ACSP.Cayley.Double.ScalarConjugation
open Matrix
noncomputable section

variable {R O : Type} [CommRing R] [NonAssocRing O] [Module R O]

def probe (O : Type) [NonAssocRing O] : Mat O :=
  !![0,1,0;1,0,0;0,0,0]

namespace Parameters
variable (P : Parameters R) (t : Rˣ)

theorem probe_mem [StarRing O] : symmetric P.weight (probe O) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [probe,weight]

theorem first_entry : act (P.rotation t) (probe O) 1 0 = P.even t • (1:O) := by
  change right (P.mat t⁻¹) (left (P.mat t) (probe O)) 1 0 = _
  simp [right,left,Fin.sum_univ_three,mat,probe]

theorem second_entry :
    act (P.rotation t) (probe O) 2 0 = (P.root.inv * P.odd t) • (1:O) := by
  change right (P.mat t⁻¹) (left (P.mat t) (probe O)) 2 0 = _
  simp [right,left,Fin.sum_univ_three,mat,probe]

theorem read_coordinates (l : O →ₗ[R] R) (one : l 1 = 1) :
    let y := act (P.rotation t) (probe O)
    l (y 1 0) + P.root.val * l (y 2 0) = t.val ∧
    l (y 1 0) - P.root.val * l (y 2 0) = t.inv := by
  dsimp only
  rw [first_entry,second_entry,map_smul,map_smul,one,smul_eq_mul,smul_eq_mul,
    mul_one,mul_one,← mul_assoc,P.root.val_inv,one_mul]
  exact ⟨P.sum t,P.difference t⟩

theorem faithful (l : O →ₗ[R] R) (one : l 1 = 1) :
    Function.Injective (fun u : Rˣ => act (P.rotation u) (probe O)) := by
  intro a b e
  have h := (P.read_coordinates a l one).1
  change act (P.rotation a) (probe O) = act (P.rotation b) (probe O) at e
  rw [e] at h
  exact Units.ext (h.symm.trans (P.read_coordinates b l one).1)

end Parameters
end
end ACSP.Cayley.Double.ScalarConjugation
