import ACSP.QuaternionDichotomy
import ACSP.HamiltonSplitting
import ACSP.StandardRows
import ACSP.ShearFixed
import ACSP.RightMatrix
import ACSP.TransvectionCenter
import ACSP.NormalForms

/-!
# Perfectness at the place of the rotation

The vector (r,0,1) is isotropic for the diagonal (1,1,c) when
r² = −c. For a division algebra this gives the normal subgroup
theorem. For a split algebra pass directly to the symplectic group.
-/
namespace ACSP.Cayley.Double
open Hermitian Arithmetic Sp
open scoped Matrix
noncomputable section

variable {L D : Type} [Field L] [CharZero L] [Ring D] [StarRing D] [Algebra L D]
    (B : QuaternionModel L D) (c : Lˣ)

include B in
theorem plane_perfect (na : B.a ≠ 0) (nb : B.b ≠ 0) {r : L} (sq : r^2 = -(c:L)) :
    Group.IsPerfect (isometries (gram (D := D) (c:L))) := by
  suffices h : Group.IsPerfect (B.hermitian (weights c)).group from
    Group.IsPerfect.ofSurjective (f := (rowEquiv B c).symm.toMonoidHom)
      (rowEquiv B c).symm.surjective
  rcases BinarySplit.norm_or_division B na with ⟨u,v,h⟩ | div
  · let δ := B.equiv.trans (BinarySplit.equiv u v h na nb)
    have adj (x : D) : δ (star x) = Matrix.adjugate (δ x) := by
      change BinarySplit.matrix u v (B.equiv (star x)) = _
      rw [B.conj]
      exact BinarySplit.adjoint u v _
    have : Group.IsPerfect (GroupSp (Fin 3) L) := Sp.perfect
    let α := (B.standardRows (weights c) δ adj).equiv
    exact Group.IsPerfect.ofSurjective (f := α.toMonoidHom) α.surjective
  · have : Nontrivial D := B.equiv.symm.injective.nontrivial
    let : IsDomain D := NoZeroDivisors.to_isDomain _
    let : FiniteDimensional L D := B.vector.finiteDimensional
    let : DivisionRing D := divisionRingOfFiniteDimensional L D
    have : CharZero D := (RingHom.charZero_iff (algebraMap L D).injective).mp inferInstance
    refine (B.isometry_normal _ (Isotropic.normal B _ ?_)).1
    refine ⟨![algebraMap L D r,0,1],?_,?_⟩
    · simp [QuaternionModel.hermitian,Fin.sum_univ_three,weights,B.star_scalar]
      rw [← pow_two,← map_pow,sq,map_neg,neg_add_cancel]
    · intro h
      exact one_ne_zero (show (1:D) = 0 from congrFun h 2)

end
end ACSP.Cayley.Double
