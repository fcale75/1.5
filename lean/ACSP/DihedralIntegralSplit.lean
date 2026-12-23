import ACSP.DihedralLocalBlocks
import ACSP.DihedralSplitTorsion

/-! # The matrix of β in an integral splitting of the order at p -/
namespace ACSP.Hermitian.Orders
open Module Submodule
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D]

open Form.UnitPair.Frame NumberField IsDedekindDomain
variable {r : ℕ}
namespace AuxiliaryOrder
variable (A : AuxiliaryOrder D r)
open Matrix
open scoped Matrix.Module
variable {V : Type} [AddCommGroup V] [Module Dᵐᵒᵖ V]
    {H : Form Dᵐᵒᵖ V} {P : H.UnitPair} {m : ℕ} (F : P.Frame m)
local notation "J" => Fin 3 ⊕ Fin m
local notation "ι" => inclusion A.S

open ACSP.Arithmetic.Dihedral.RankOne
variable [Fact A.p.Prime]

structure IntegralSplit (A : AuxiliaryOrder D r) [Fact A.p.Prime] where
  matrix : A.S →+* Matrix (Fin 2) (Fin 2) ℤ_[A.p]
  star_matrix : ∀ x, matrix (star x) = (matrix x).adjugate
  onto : Function.Surjective (PadicInt.toZMod.mapMatrix.comp matrix)
  divisible : ∀ x, PadicInt.toZMod.mapMatrix (matrix x) = 0 → ∃ y, x = A.p • y

namespace IntegralSplit
variable {A} (S : IntegralSplit A)

def betaMatrix := S.matrix A.b

theorem determinant : S.betaMatrix.det = (A.p : ℤ_[A.p]) := by
  have h := congrArg S.matrix A.norm
  rw [map_mul,S.star_matrix,adjugate_mul,map_natCast] at h
  have a := congrArg (fun z : Matrix (Fin 2) (Fin 2) ℤ_[A.p] => z 0 0) h
  simpa [betaMatrix,Matrix.smul_apply,Matrix.natCast_apply] using a

theorem trace : S.betaMatrix 0 0 + S.betaMatrix 1 1 = 2 := by
  have h : A.b + star A.b = 1 + 1 := by
    have neg : star A.u = -A.u := Subtype.ext A.pure
    rw [b,beta,star_add,star_add,star_one,neg]
    abel
  have t := congrArg S.matrix h
  rw [map_add,map_add,S.star_matrix,adjugate_fin_two,map_one] at t
  have a := congrArg (fun z : Matrix (Fin 2) (Fin 2) ℤ_[A.p] => z 0 0) t
  simpa [betaMatrix,one_add_one_eq_two] using a

variable [CharZero D]

theorem test (g : F.levelTwo (inclusion A.S)) :
    g ∈ A.common F ↔
      ∀ w : (Fin 3 ⊕ Fin m) → Fin 2 → ZMod A.p,
      (∀ j, PadicInt.toZMod.mapMatrix S.betaMatrix *ᵥ w j = 0) →
      ∀ j, PadicInt.toZMod.mapMatrix S.betaMatrix *ᵥ
        residueAction (S.matrix.mapMatrix (F.integralRep (inclusion A.S) g)) w j = 0 := by
  let red := PadicInt.toZMod.mapMatrix.comp S.matrix
  let : Module A.S (Fin 2 → ZMod A.p) := Module.compHom _ red
  have killed (v : Fin 2 → ZMod A.p) : A.p • v = 0 := by
    funext j
    simp [Pi.smul_apply,nsmul_eq_mul]
  rw [A.split_stabilizer F killed red S.onto S.divisible]
  have h (w : (Fin 3 ⊕ Fin m) → Fin 2 → ZMod A.p) :
      A.b • w = 0 ↔ ∀ j, PadicInt.toZMod.mapMatrix S.betaMatrix *ᵥ w j = 0 := by
    exact funext_iff
  simp only [h]
  rfl

end IntegralSplit
end AuxiliaryOrder
end
end ACSP.Hermitian.Orders
