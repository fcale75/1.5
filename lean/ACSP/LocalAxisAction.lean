import ACSP.QuaternionOrder

/-!
# The norm-one action in the local isometry groups

Multiplication by the inverse on the right is continuous in the matrix
topology. The action commutes with scalar extension at every prime.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain FiniteIdeles
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L M : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {Y : AmbientPlane B d M}
local notation "Pl" => HeightOneSpectrum (𝓞 F)

namespace LocalAlgebras
open Module
variable (J : LocalAlgebras B P) (Q : Y.LocalActions)

def unitaryAt (v : Pl) : (P.norms.n v).ker →* unitary (B.completed v) where
  toFun g := ⟨(J.model v g.val).val, by
    have h := (J.norm v g.val).symm
    rw [MonoidHom.mem_ker.mp g.property,Units.val_one,map_one] at h
    exact Unitary.mem_iff.mpr ⟨((B.localModel _).comm _).symm.eq.trans h,h⟩⟩
  map_one' := Subtype.ext (congrArg Units.val (map_one (J.model v)))
  map_mul' g h := Subtype.ext (congrArg Units.val (map_mul (J.model v) g.val h.val))

theorem unitaryAt_units (v : Pl) (g : (P.norms.n v).ker) :
    Unitary.toUnits (J.unitaryAt v g) = J.model v g.val := Units.ext rfl

theorem unitaryAt_injective (v : Pl) : Function.Injective (J.unitaryAt v) := by
  intro g h e
  apply Subtype.ext
  apply (J.model v).injective
  rw [← J.unitaryAt_units,← J.unitaryAt_units,e]

theorem unitaryAt_continuous (v : Pl) : Continuous (J.unitaryAt v) :=
  (Units.continuous_val.comp ((J.model v).continuous.comp continuous_subtype_val)).subtype_mk _

def localAxis (v : Pl) : (P.norms.n v).ker →* M.G v :=
  let f := algebraMap F (v.adicCompletion F)
  (Q.model v).symm.toMonoidHom.comp
    (((B.localModel f).axis (localDiagonal d f) 2).comp (J.unitaryAt v))

theorem localAxis_apply (v : Pl) (g : (P.norms.n v).ker) :
    Q.model v (J.localAxis Q v g) =
      (B.localModel (algebraMap F (v.adicCompletion F))).axis
        (localDiagonal d (algebraMap F (v.adicCompletion F))) 2 (J.unitaryAt v g) :=
  (Q.model v).apply_symm_apply _

theorem localAxis_injective (v : Pl) : Function.Injective (J.localAxis Q v) :=
  (Q.model v).symm.injective.comp (((B.localModel (algebraMap F (v.adicCompletion F))).axis_injective
    (localDiagonal d (algebraMap F (v.adicCompletion F))) 2).comp (J.unitaryAt_injective v))

theorem localAxis_continuous (v : Pl) : Continuous (J.localAxis Q v) := by
  apply (Q.topology v).continuous_iff.mpr
  apply continuous_pi
  intro z
  apply continuous_pi
  intro i
  simp only [Function.comp_def,J.localAxis_apply,axis_apply]
  by_cases h : i = 2
  · simp only [ite_eq_left h]
    exact continuous_const.mul (continuous_subtype_val.comp (J.unitaryAt_continuous v)).star
  simp only [ite_eq_right h]
  exact continuous_const

theorem localAxis_rational (v : Pl) (u : unitary D) :
    Y.loc v (B.axis d 2 u) =
      J.localAxis Q v (P.norms.coordinate v (J.points.normOne u)) := by
  let f := algebraMap F (v.adicCompletion F)
  let g := P.norms.coordinate v (J.points.normOne u)
  have val : (J.unitaryAt v g).val = B.toLocal f u.val :=
    congrArg Units.val (J.rational_apply v (Unitary.toUnits u))
  apply (Q.model v).injective
  rw [Q.diagonal,J.localAxis_apply]
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply (Pi.basisFun (B.completed v) (Fin 3)).ext
  intro i
  change (B.localGroup d f (B.axis d 2 u)).val (Pi.basisFun (B.completed v) (Fin 3) i) =
    ((B.localModel f).axis (localDiagonal d f) 2 (J.unitaryAt v g)).val
      (Pi.basisFun (B.completed v) (Fin 3) i)
  rw [← basis_map (B.toLocal f) i,localGroup,extendGroup_point]
  funext k
  simp only [Function.comp_apply,axis_apply,val,← B.local_star]
  split <;> simp [map_mul]

end LocalAlgebras
end
end ACSP.Arithmetic
