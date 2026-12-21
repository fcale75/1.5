import ACSP.ParityChoices

/-! # The level comparison follows from classical forms and Galois theory -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
namespace FiniteIsometries
open AmbientPlane.LocalActions

open TwoLines FiniteIdeles

namespace AtOdd
variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (good : ∀ q : S, regularAt B q.val)
    (C : FiniteIdeles.Reciprocity F) {R : ReductionAtTwo B r}
    (M : (Galois F →* GL (Fin 2) (Coeff 2)) → Prop)

variable (U : AtReduction J R) {W Z : Submodule (Coeff 2) (P.norms.ν.ker → Coeff 2)}
    {A E G : Set (HeightOneSpectrum (𝓞 F))} {ε : TwoLines.Quadratic (Galois F)}


set_option maxHeartbeats 1200000 in
theorem comparison (H : GaloisInput C) (cl : ClassicalInput J d S good C M U) :
    LevelComparison J d S good C R M := by
  intro β _ W le Z lz pair _ ε root _
  obtain ⟨v,ne,⟨c⟩⟩ := auxiliary_integral B r
  let a := radicand B (r.asIdeal.inertiaDeg ℤ) β
  let allowed (w : Pl) := w ≠ r ∧ w ≠ v ∧ UnramifiedAt J d β W Z w ∧
    Nonempty (OddFrobenius (C.decomposition w) (C.inertia w) (C.frob w) a)
  have all : ∀ᶠ w in cofinite, allowed w := by
    filter_upwards [eventually_cofinite_ne r,eventually_cofinite_ne v,
      unramified_almost J d β R le lz pair,action_almost C H a] with w nr nv ok hw
    exact ⟨nr,nv,ok,hw⟩
  let T := {w | ¬allowed w}
  have fin : T.Finite := eventually_cofinite.mp all
  have ok (w) (hw : w ∉ T) : allowed w := not_not.mp hw
  have hr : r ∈ T := fun h => h.1 rfl
  have sp : v ∈ T := fun h => h.2.1 rfl
  refine ⟨{
    exceptional := T
    bad := fin
    values := fun w _ => H.unramified w (Set.notMem_empty _)
    inertia := H.inside
    good := {w | degreeOne w ∧ w ∉ T}
    dense := H.dense_outside fin
    degree := fun _ h => h.1.2.2.1
    odd := fun _ h => h.1.2.2.2
    action := fun w h => (ok w h.2).2.2.2.some
    emb := fun w _ => C.completion w
    base := fun _ _ _ => rfl
    input := ?_ }⟩
  intro X
  exact atChoices J d S good C M U cl fin hr sp ne (fun w hw => (ok w hw).2.2.1)
    (fun _ h => h.1) (fun _ h => h.2) X c root

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

