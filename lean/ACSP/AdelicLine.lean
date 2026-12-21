import ACSP.SplitUnitaryData

/-!
# The norm-one group on the last coordinate

The adelic action is the product of the local actions. For commutation
with the rational stabilizer, it suffices to check that its image still
fixes the last vector at every completion.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {t m n ℓ : ℕ} [Fact t.Prime] [Fact m.Prime] [Fact n.Prime] [Fact ℓ.Prime]
    {L M : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {Y : AmbientPlane B d M} {U : OpenSubgroup M.H}
local notation "Pl" => HeightOneSpectrum (𝓞 F)

attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation
open Module SplitUnitary Sp.Line
variable {P : LocalGroups.LocalNorms (F := F) L}

variable (v : HeightOneSpectrum (𝓞 F))
local notation "f" => algebraMap F (v.adicCompletion F)

theorem AmbientPlane.LocalActions.fixes (Q : Y.LocalActions)
    {g : (B.hermitian d).group} (hg : g ∈ B.stabilizer d) :
    (Q.model v (Y.loc v g)).val (Pi.basisFun (B.completed v) (Fin 3) 2) =
      Pi.basisFun (B.completed v) (Fin 3) 2 := by
  rw [Q.diagonal,← basis_map (B.toLocal f) 2,localGroup,extendGroup_point,
    (B.stabilizer_iff d g).mp hg]

namespace LocalAlgebras

variable (J : LocalAlgebras B P) (Q : Y.LocalActions) (std : Q.standard)

theorem axis_rational (u : unitary D) :
    Y.diagonal (B.axis d 2 u) = (J.axis Q std).action (J.points.normOne u) := by
  apply RestrictedProduct.ext
  exact fun w => J.localAxis_rational Q w u

theorem axis_commutes (y : P.norms.ν.ker) (g : (B.hermitian d).group)
    (hg : g ∈ B.stabilizer d) :
    Commute ((J.axis Q std).action y) (Y.diagonal g) := by
  apply RestrictedProduct.ext
  intro w
  change J.localAxis Q w (P.norms.coordinate w y) * Y.loc w g =
    Y.loc w g * J.localAxis Q w (P.norms.coordinate w y)
  apply (Q.model w).injective
  rw [map_mul,map_mul,J.localAxis_apply]
  exact ((B.localModel _).axis_commute _ _ _ _ (Q.fixes w hg)).eq

def unitsAt : unitary (B.completed v) →* L.G v :=
  (J.model v).symm.toMulEquiv.toMonoidHom.comp Unitary.toUnits

theorem unit_norm (u : unitary (B.completed v)) :
    P.norms.n v (J.unitsAt v u) = 1 := by
  apply Units.ext
  apply (algebraMap (v.adicCompletion F) (B.completed v)).injective
  rw [J.norm]
  change ((J.model v) ((J.model v).symm (Unitary.toUnits u))).val *
    star ((J.model v) ((J.model v).symm (Unitary.toUnits u))).val = _
  rw [ContinuousMulEquiv.apply_symm_apply,Units.val_one,map_one]
  exact (Unitary.mem_iff.mp u.property).2

def lineAt : unitary (B.completed v) →* P.norms.ν.ker :=
  P.norms.single (J.unitsAt v) (J.unit_norm v)

set_option maxHeartbeats 650000 in
theorem act_at (u : unitary (B.completed v)) (g : M.G v)
    (hg : Q.model v g = (B.localModel f).axis (localDiagonal d f) 2 u) :
    (M.factor v).incl g = (J.axis Q std).action (J.lineAt v u) := by
  refine Eq.trans ?_ ((J.axis Q std).single (J.unitsAt v) (J.unit_norm v) u).symm
  apply congrArg (M.factor v).incl
  apply (Q.model v).injective
  change Q.model v g = Q.model v (J.localAxis Q v _)
  rw [hg,J.localAxis_apply]
  exact congrArg _ (Subtype.ext (congrArg Units.val
    ((J.model v).apply_symm_apply (Unitary.toUnits u))).symm)

def firstLine (d : Fin 3 → Fˣ) (x : Place B ℚ_[t]) : SL ℚ_[t] →* P.norms.ν.ker :=
  (J.lineAt x.prime).comp (x.completedLine d).symm.toMonoidHom

theorem first_axis (x : Place B ℚ_[t]) (g : SL ℚ_[t]) :
    (Q.chart x).place.factor.incl (x.axisSL d g) =
      (J.axis Q std).action (J.firstLine d x g) := by
  obtain ⟨u,rfl⟩ := (x.completedLine d).surjective g
  unfold firstLine
  rw [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply]
  exact J.act_at x.prime Q std u _ ((Q.symplectic_apply x _).trans (x.completed_axis d u))

end LocalAlgebras

end
end ACSP.Arithmetic
