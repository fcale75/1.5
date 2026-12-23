import ACSP.FiniteAdelicPoints

/-! # The rational diagonal and evaluation of a quaternionic matrix -/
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

def matrixEntries (g : (B.hermitian d).group) (l : Vars I) : F :=
  B.vector.symm (columns (B.hermitian d) g l.1 l.2.1 l.2.2.1) l.2.2.2

open FiniteIsometries in
theorem matrixEntries_diagonal [DecidableEq I] (g : (B.hermitian d).group) (l : Vars I) :
    finiteEntries B d (FiniteIsometries.diagonal B d g) l =
      algebraMap F 𝔸ᶠ[F] (matrixEntries B d g l) := by
  apply FiniteAdeleRing.ext
  intro v
  obtain ⟨c,i,j,k⟩ := l
  let T := factors B d
  have e : oriented (T.loc v g) c = T.loc v (oriented g c) := by
    cases c
    · rfl
    exact (map_inv _ _).symm
  change IntegralCoefficients.homeo B v
    ((T.model v (oriented (T.loc v g) c)).val (Pi.basisFun (B.completed v) I i) j) k =
      algebraMap F (v.adicCompletion F) (matrixEntries B d g (c,i,j,k))
  rw [e,T.loc_apply,← basis_map (B.toLocal (algebraMap F (v.adicCompletion F))) i,
    localGroup,extendGroup_point]
  fin_cases k <;> rfl

def matrixAction (c : Bool) (y : I → E) : (Vars I → F) →+ (I → E) where
  toFun z j := ∑ i, y i * B.vector (fun k => z (c,i,j,k))
  map_zero' := by
    funext j
    simp only [Pi.zero_apply,show (fun _ : Fin 4 => (0:F)) = 0 from rfl,
      map_zero,mul_zero,Finset.sum_const_zero]
  map_add' z w := by
    funext j
    have h (i : I) : (fun k => (z+w) (c,i,j,k)) =
        (fun k => z (c,i,j,k)) + (fun k => w (c,i,j,k)) := rfl
    rw [Pi.add_apply,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [h,map_add,mul_add]

omit [NumberField F] in
theorem matrixAction_entries (g : (B.hermitian d).group) (c : Bool) (y : I → E) :
    matrixAction B c y (matrixEntries B d g) = (oriented g c).val y := by
  funext j
  change (∑ i, y i * B.vector (B.vector.symm (columns (B.hermitian d) g c i j))) = _
  simp only [LinearEquiv.apply_symm_apply,← value,recover]
  rfl

end
end ACSP.Arithmetic.Dihedral
