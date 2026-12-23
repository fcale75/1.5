import ACSP.DihedralEntries

/-! # Matrix entries for an action extended by the identity on a complement -/
namespace ACSP.Arithmetic.Dihedral
open NumberField IsDedekindDomain Topology Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing TensorProduct
noncomputable section

open Hermitian.ScalarPoints.Equations AmbientPlane.LocalActions Module
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F E I : Type} [Field F] [DivisionRing E] [StarRing E]
    [Algebra F E] [Fintype I] (B : QuaternionModel F E) (d : I → Fˣ)
set_option maxHeartbeats 1100000

variable {K D J : Type} [Field K] [DivisionRing D] [StarRing D] [Algebra K D] [Fintype J]
    (R : QuaternionModel K D) (a : J → Kˣ)
    (u : (J → D) →+ (I → E)) (v : (I → E) →+ (J → D))

def changeEntries : (Vars I → F) →+ (Vars J → K) where
  toFun z l := R.vector.symm
    (v (matrixAction B l.1 (u (Pi.basisFun D J l.2.1)) z) l.2.2.1) l.2.2.2
  map_zero' := by funext l; simp
  map_add' x y := by funext l; simp

def fixedEntries (l : Vars J) : K :=
  let y := Pi.basisFun D J l.2.1
  R.vector.symm ((y - v (u y)) l.2.2.1) l.2.2.2

variable (π : (B.hermitian d).group →* (R.hermitian a).group)

theorem changeEntries_apply (g : (B.hermitian d).group) (l : Vars J) :
    changeEntries B R u v (matrixEntries B d g) l =
      R.vector.symm (v ((oriented g l.1).val (u (Pi.basisFun D J l.2.1))) l.2.2.1) l.2.2.2 := by
  change R.vector.symm (v (matrixAction B _ _ (matrixEntries B d g)) _) _ = _
  rw [matrixAction_entries]

theorem oriented_map {Γ H : Type} [Group Γ] [Group H] (φ : Γ →* H) (g : Γ) (c : Bool) :
    oriented (φ g) c = φ (oriented g c) := by
  cases c
  · rfl
  exact (map_inv _ _).symm

theorem extended_entries
    (h : ∀ g y, (π g).val y = v (g.val (u y)) + (y - v (u y))) (g : (B.hermitian d).group) :
    changeEntries B R u v (matrixEntries B d g) + fixedEntries R u v =
      matrixEntries R a (π g) := by
  funext l
  rw [Pi.add_apply,changeEntries_apply]
  let y := Pi.basisFun D J l.2.1
  change _ + R.vector.symm ((y - v (u y)) l.2.2.1) l.2.2.2 =
    R.vector.symm ((oriented (π g) l.1).val y l.2.2.1) l.2.2.2
  rw [oriented_map,h,Pi.add_apply,map_add,Pi.add_apply]

theorem projected_entries
    (h : ∀ g x, u ((π g).val (v x)) = g.val x) (g : (B.hermitian d).group) :
    changeEntries R B v u (matrixEntries R a (π g)) = matrixEntries B d g := by
  funext l
  rw [changeEntries_apply,oriented_map,h]
  rfl

end
end ACSP.Arithmetic.Dihedral
