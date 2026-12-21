import ACSP.FiniteIsometries
import ACSP.WeakDiagonal

/-!
# A norm-one group acting on one coordinate of an arbitrary diagonal form
-/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open scoped NumberField.AdeleRing Quaternion
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Fintype I] [DecidableEq I] {B : QuaternionModel F D} {d : I → Fˣ}
    {M : LocalGroups (HeightOneSpectrum (𝓞 F))}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
variable {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L}

namespace LocalAlgebras
variable (J : LocalAlgebras B P) (Q : IsometryFactors B d M) (l : I)


def coordinateAction (v : Pl) : (P.norms.n v).ker →* M.G v :=
  let f := algebraMap F (v.adicCompletion F)
  (Q.model v).symm.toMonoidHom.comp
    (((B.localModel f).axis (localDiagonal d f) l).comp (J.unitaryAt v))

theorem coordinateAction_apply (v : Pl) (g : (P.norms.n v).ker) :
    Q.model v (J.coordinateAction Q l v g) =
      (B.localModel (algebraMap F (v.adicCompletion F))).axis
        (localDiagonal d (algebraMap F (v.adicCompletion F))) l (J.unitaryAt v g) :=
  (Q.model v).apply_symm_apply _

theorem coordinateAction_injective (v : Pl) : Function.Injective (J.coordinateAction Q l v) :=
  (Q.model v).symm.injective.comp (((B.localModel (algebraMap F (v.adicCompletion F))).axis_injective
    (localDiagonal d (algebraMap F (v.adicCompletion F))) l).comp (J.unitaryAt_injective v))

theorem coordinateAction_continuous (v : Pl) : Continuous (J.coordinateAction Q l v) := by
  apply (Q.topology v).continuous_iff.mpr
  apply continuous_pi
  intro z
  apply continuous_pi
  intro i
  simp only [Function.comp_def,J.coordinateAction_apply,axis_apply]
  by_cases h : i = l
  · simp only [ite_eq_left h]
    exact continuous_const.mul (continuous_subtype_val.comp (J.unitaryAt_continuous v)).star
  simp only [ite_eq_right h]
  exact continuous_const

theorem coordinateAction_rational (v : Pl) (u : unitary D) :
    Q.loc v (B.axis d l u) =
      J.coordinateAction Q l v (P.norms.coordinate v (J.points.normOne u)) := by
  let f := algebraMap F (v.adicCompletion F)
  let g := P.norms.coordinate v (J.points.normOne u)
  have val : (J.unitaryAt v g).val = B.toLocal f u.val :=
    congrArg Units.val (J.rational_apply v (Unitary.toUnits u))
  apply (Q.model v).injective
  rw [Q.loc_apply,J.coordinateAction_apply]
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply (Pi.basisFun (B.completed v) I).ext
  intro i
  change (B.localGroup d f (B.axis d l u)).val (Pi.basisFun (B.completed v) I i) =
    ((B.localModel f).axis (localDiagonal d f) l (J.unitaryAt v g)).val
      (Pi.basisFun (B.completed v) I i)
  rw [← basis_map (B.toLocal f) i,localGroup,extendGroup_point]
  funext k
  simp only [Function.comp_apply,axis_apply,val,← B.local_star]
  split <;> simp [map_mul]

theorem coordinateIntegral (v : Pl) (g : (P.norms.n v).ker)
    (h : integralCoefficients B v (J.model v g.val).inv) : Q.integral v (J.coordinateAction Q l v g) := by
  intro i j
  rw [J.coordinateAction_apply,axis_apply]
  have hi : integralCoefficients B v (star (J.unitaryAt v g).val) := by
    rw [← J.unitaryAt_units] at h
    exact h
  by_cases e : i = j
  · subst j
    rw [Pi.basisFun_apply,Pi.single_eq_same,one_mul]
    split
    · exact hi
    exact integral_one _
  rw [Pi.basisFun_apply,Pi.single_eq_of_ne (Ne.symm e),zero_mul,ite_self]
  exact integral_zero _

theorem coordinate_preserves (h : Q.standard) :
    ∀ᶠ v in cofinite, ∀ g : (P.norms.n v).ker, g.val ∈ L.K v → J.coordinateAction Q l v g ∈ M.K v := by
  filter_upwards [h,J.order] with v hv ord
  intro g hg
  rw [hv,← map_inv]
  exact ⟨J.coordinateIntegral Q l v g ((ord _).mp hg).2,
    J.coordinateIntegral Q l v g⁻¹ ((ord _).mp ((L.K v).inv_mem hg)).2⟩

def coordinateAxis (h : Q.standard) : LocalGroups.Axis P.norms M where
  a := J.coordinateAction Q l
  inj := J.coordinateAction_injective Q l
  ct := J.coordinateAction_continuous Q l
  integral := J.coordinate_preserves Q l h

end LocalAlgebras
end
end ACSP.Arithmetic
