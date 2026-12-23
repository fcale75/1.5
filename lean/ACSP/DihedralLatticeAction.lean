import ACSP.DihedralIntegralSplit
import ACSP.DihedralIntegralGraph

/-! # The adelic action of the level subgroup

Map integral matrices to the product of the endomorphism ring away
from p and the two by two blocks at p. The dual isogeny makes
right cancellation valid simultaneously at all places.
-/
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
open ACSP.Arithmetic.Dihedral
variable [CharZero D]
    {G X : Type} [Group G] [TopologicalSpace G] [Ring X]
    [TopologicalSpace X] [IsTopologicalRing X] [T2Space X]
local notation "blk" => Matrix (Fin 3 ⊕ Fin m) (Fin 3 ⊕ Fin m) (Matrix (Fin 2) (Fin 2) ℤ_[A.p])
local notation "Δ" => F.levelTwo (inclusion A.S)

structure LatticeAction (F : P.Frame m) (S : IntegralSplit A)
    (q : Levels.Hat (F.levelTwo (inclusion A.S)) →* G)
    (X : Type) [Ring X] [TopologicalSpace X] where
  cont : Continuous q
  onto : Function.Surjective q
  away : Matrix (J) (J) A.S →+* X
  torsionFree : Function.Injective (fun x : X => A.p • x)
  mat : G →* X × blk
  inj : Function.Injective mat
  continuous : Continuous mat
  rational : ∀ g, mat (q (Levels.inclusion _ g)) =
    (away.prod S.matrix.mapMatrix) (F.integralRep (inclusion A.S) g)

namespace LatticeAction
variable {A F} {S : IntegralSplit A} {q : Levels.Hat (F.levelTwo (inclusion A.S)) →* G}
    (C : LatticeAction A F S q X)

def full : Matrix (J) (J) A.S →+* X × blk := C.away.prod S.matrix.mapMatrix

include C in
omit [IsTopologicalRing X] [T2Space X] [CharZero D] in
theorem cancel_p {x y : X × blk} (eq : A.p • x = A.p • y) : x = y := by
  apply Prod.ext
  · exact C.torsionFree (congrArg Prod.fst eq)
  apply Matrix.ext
  intro i j
  apply Matrix.ext
  intro l n
  have h := congrArg (fun z : X × blk => z.2 i j l n) eq
  change (A.p • x.2) i j l n = (A.p • y.2) i j l n at h
  simp only [Matrix.smul_apply,nsmul_eq_mul] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr A.prime.ne_zero) h

def graph : IntegralIsogeny q (A.common F) (A.other F) (X × blk) where
  cont := C.cont
  onto := C.onto
  mat := C.mat
  β := C.full (Matrix.scalar _ A.b)
  left := C.continuous.mul continuous_const
  right := continuous_const.mul C.continuous
  cancel := by
    intro x y h
    have e := congrArg (fun z => z * C.full (Matrix.scalar _ (star A.b))) h
    dsimp only at e
    rw [mul_assoc,mul_assoc,← map_mul,A.adjoint_product.2,map_nsmul,map_one,
      mul_smul_comm,mul_smul_comm,mul_one,mul_one] at e
    exact C.inj (C.cancel_p e)
  square g := by
    rw [C.rational,C.rational]
    change C.full _ * C.full _ = C.full _ * C.full _
    rw [← map_mul,← map_mul,A.commute_matrix]

omit [T2Space X] in
theorem local_beta : C.graph.β.2 = Matrix.scalar (J) S.betaMatrix := by
  change S.matrix.mapMatrix (Matrix.scalar (J) A.b) = _
  ext i j
  simp [RingHom.mapMatrix_apply,Matrix.scalar_apply,Matrix.diagonal_apply,
    apply_ite S.matrix,IntegralSplit.betaMatrix]

end LatticeAction
end AuxiliaryOrder
end
end ACSP.Hermitian.Orders
