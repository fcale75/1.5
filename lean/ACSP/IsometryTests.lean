import ACSP.SplitProduct
import ACSP.OddIsometryForm
import ACSP.CharacterCoordinates
import ACSP.RecognizeHamilton

/-!
# The quaternion algebra detected by a non-invariant character

The coefficient field is kept fixed through restriction to a plane.
Only the argument at the places over two uses the classification
of quaternion algebras. The metaplectic kernel enters afterwards.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D]
    {B : QuaternionModel F D}

namespace FiniteIsometries
variable {d : Fin 3 → Fˣ} (norm : B.NormTheorem)
local notation "S" => factors B d
local notation "s" => standard B d

/-- In the odd case one ramified prime suffices. -/
structure Tests (norm : B.NormTheorem) (U : OpenSubgroup (groups B d).H) : Prop where
  odd : Nonempty (RamifiedPrime B) →
    ∃ r : RamifiedPrime B,
      ∃ Δ : (r.model.coordinates (FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B))
        ((S).actions s) ((S).plane_standard s)).Definite,
          Nonempty (PlaneCoordinates.Hypotheses Δ U)
  split : B.splitAway →
    SplitHypotheses (FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)) U
  localGlobal : B.Invariants

private theorem hyp_inputs {K A : Type} [Field K] [NormedDivisionRing A] [StarRing A]
    [Algebra K A] {r : Ramified B K A}
    {L M : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {Y : AmbientPlane B d M} {P : LocalGroups.LocalNorms (F := F) L}
    {V : DivisionModel r} {Z : LocalAlgebras B P}
    {Q : Y.LocalActions} {std : Q.standard}
    {Δ : (V.coordinates Z Q std).Definite} {U : OpenSubgroup M.H}
    [CharZero K] [CharZero A] [IsUltrametricDist A] [NormedStarGroup A]
    [Group.IsPerfect (r.group d)] [IsSimpleGroup (r.group d ⧸ Subgroup.center (r.group d))]
    (H : PlaneCoordinates.Hypotheses Δ U) (cp : IsCompact (U : Set M.H))
    (dense : DenseRange Y.diagonal) : OddInputs Y.diagonal U :=
  ⟨K,A,P.norms.ν.ker,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    r,inferInstance,inferInstance,H.adelic cp dense⟩

set_option maxHeartbeats 450000 in
theorem Tests.plane {U : OpenSubgroup (groups B d).H} (input : Tests norm U)
    (hd : B.definite)
    (cp : IsCompact (U : Set (groups B d).H)) (dense : DenseRange ((S).diagonal s)) :
    PlaneHypotheses ((S).diagonal s) U := by
  refine ⟨?_,fun hs => (input.split hs).arithmetic hd cp dense,input.localGlobal⟩
  intro ne
  obtain ⟨r,Δ,⟨H⟩⟩ := input.odd (RamifiedPrime.exists_iff.mpr ne)
  have : Group.IsPerfect (r.ramified.group d) :=
    (r.structure_at norm d).1
  have : IsSimpleGroup (r.ramified.group d ⧸ Subgroup.center (r.ramified.group d)) :=
    (r.structure_at norm d).2
  exact hyp_inputs H cp dense

end FiniteIsometries

end
end ACSP.Arithmetic
