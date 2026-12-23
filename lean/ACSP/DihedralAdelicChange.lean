import ACSP.DihedralRecovery
import ACSP.DihedralChangeEntries

/-! # Adelic restriction of scalars for an action extended by the identity -/
namespace ACSP.Arithmetic.Dihedral
open NumberField IsDedekindDomain Topology Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing TensorProduct
noncomputable section

open Hermitian.ScalarPoints.Equations AmbientPlane.LocalActions Module
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F E I : Type} [Field F] [NumberField F] [DivisionRing E] [StarRing E]
    [Algebra F E] [Fintype I] (B : QuaternionModel F E) (d : I → Fˣ)
set_option maxHeartbeats 1100000

variable {D J : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D] [Fintype J]
    [DecidableEq I] [DecidableEq J] (R : QuaternionModel ℚ D) (a : J → ℚˣ)
    (u : (J → D) →+ (I → E)) (v : (I → E) →+ (J → D))
open FiniteIsometries

theorem adelic_change (π : (B.hermitian d).group →* (R.hermitian a).group)
    (dense : DenseRange (FiniteIsometries.diagonal B d))
    (proj : ∀ x, u (v x) = x)
    (action : ∀ g y, (π g).val y = v (g.val (u y)) + (y - v (u y))) :
    ∃ η : (groups B d).H →* (groups R a).H, IsClosedEmbedding η ∧
      (∀ g, η (FiniteIsometries.diagonal B d g) = FiniteIsometries.diagonal R a (π g)) ∧
      ∀ z b, finiteEntries R a (η z) b =
        extendEntries (changeEntries B R u v) (finiteEntries B d z) b +
          algebraMap ℚ 𝔸ᶠ[ℚ] (fixedEntries R u v b) := by
  have inverse (g : (B.hermitian d).group) (x : I → E) :
      u ((π g).val (v x)) = g.val x := by simp only [action,proj,sub_self,add_zero]
  exact adelic_of_affine (changeEntries R B v u) (FiniteIsometries.diagonal B d)
    ((FiniteIsometries.diagonal R a).comp π) dense
    (finiteEntries_closed B d) (finiteEntries_closed R a)
    (matrixEntries B d) (matrixEntries R a ∘ π)
    (matrixEntries_diagonal B d) (fun g => matrixEntries_diagonal R a (π g))
    (changeEntries B R u v) (fixedEntries R u v) (extended_entries B d R a u v π action)
    (projected_entries B d R a u v π inverse)

end
end ACSP.Arithmetic.Dihedral
