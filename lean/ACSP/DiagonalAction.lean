import ACSP.PositiveTorus
import ACSP.SplitNormOne

/-!
# The diagonal Levi on the symplectic coordinates

The coordinates of each quaternionic line are the two entries in
a row of its matrix, with the second scaled by the Gram coefficient.
-/
namespace ACSP
open Sp Hermitian Hermitian.QuaternionModel Matrix Module
open scoped Matrix
noncomputable section
variable {I P : Type*} [Field P] [Fintype I] [DecidableEq I]

namespace Sp
theorem torus_left (a : I → Pˣ) (x : Vec I P) (i : I) :
    act (levi (gramMatrix a)) x (.inl i) = (a i).val * x (.inl i) := by
  change (fromBlocks (gramMatrix a).val 0 0 (gramMatrix a).invᵀ *ᵥ x) (.inl i) = _
  rw [fromBlocks_mulVec,zero_mulVec,add_zero]
  exact mulVec_diagonal _ _ _

theorem torus_right (a : I → Pˣ) (x : Vec I P) (i : I) :
    act (levi (gramMatrix a)) x (.inr i) = (a i).inv * x (.inr i) := by
  change (fromBlocks (gramMatrix a).val 0 0 (gramMatrix a).invᵀ *ᵥ x) (.inr i) = _
  rw [fromBlocks_mulVec,zero_mulVec,zero_mulVec,zero_add]
  simp [gramMatrix,mulVec_diagonal]

theorem torus_commute (a b : I → Pˣ) : Commute (levi (gramMatrix a)) (levi (gramMatrix b)) := by
  apply Commute.map _ levi
  apply Units.ext
  change (gramMatrix a).val * (gramMatrix b).val = (gramMatrix b).val * (gramMatrix a).val
  simp only [gramMatrix,diagonal_mul_diagonal,mul_comm]

def twoSigns (P : Type*) [Field P] := levi (gramMatrix ![(1:Pˣ),-1,-1])

theorem twoSigns_vectors (P : Type*) [Field P] :
    ∃ x y : Vec (Fin 3) P, x ≠ 0 ∧ y ≠ 0 ∧
      act (twoSigns P) x = x ∧ act (twoSigns P) y = -y := by
  let u (i : Fin 3) : Vec (Fin 3) P := Pi.single (.inl i) 1
  have nz (i : Fin 3) : u i ≠ 0 := by
    intro h
    simpa [u] using congrFun h (.inl i)
  refine ⟨u 0,u 1,nz 0,nz 1,?_,?_⟩ <;> funext j <;> cases j with
  | inl j => fin_cases j <;> simp [twoSigns,torus_left,u]
  | inr j => simp [twoSigns,torus_right,u]

end Sp

namespace SplitUnitary
variable {D : Type*} [Ring D] (δ : D ≃+* Two P) (d : I → Pˣ)

theorem row_left (x : I → D) (r : Fin 2) (i : I) :
    row δ (Pi.basisFun D I) (gramMatrix d) x r (.inl i) = δ (x i) r 0 := by
  simp [row,block,coeff]

theorem row_right (x : I → D) (r : Fin 2) (i : I) :
    row δ (Pi.basisFun D I) (gramMatrix d) x r (.inr i) = (d i).val * δ (x i) r 1 := by
  simp [row,block,coeff,gramMatrix,mulVec_diagonal]

end SplitUnitary
end
end ACSP
