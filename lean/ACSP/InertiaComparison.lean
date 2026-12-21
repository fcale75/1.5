import ACSP.InertiaFrobenius

/-! # Generating a decomposition group by inertia and Frobenius -/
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
open LocalInertia
attribute [local instance] LocalInertia.closureNorm LocalInertia.ultra
local notation "Ω" => AlgebraicClosure (v.adicCompletion F)
variable (C : FiniteIdeles.Reciprocity F)


theorem inertia_input (hi : usualInertia C) (hf : usualFrobenius C) : InertiaInput C := by
  refine ⟨hi.unramified C,fun w => ?_,fun w => ?_,fun _ => hi.residue C⟩
  · rw [hi w]
    exact Subgroup.map_le_range _ _
  · let A := Subgroup.closure (insert (C.frob w) (C.inertia w : Set (Galois F)))
    let H : ClosedSubgroup (Galois (w.adicCompletion F)) :=
      ⟨A.topologicalClosure.comap (C.decomposition w),
        A.isClosed_topologicalClosure.preimage (C.decomposition_continuous w)⟩
    have inc : LocalInertia.inertia (w.adicCompletion F) ≤ H.toSubgroup := by
      intro g hg
      apply A.le_topologicalClosure
      apply Subgroup.subset_closure
      right
      rw [hi w]
      exact ⟨g,hg,rfl⟩
    have mem : C.lift w ∈ H := by
      apply A.le_topologicalClosure
      apply Subgroup.subset_closure
      left
      exact AlgEquiv.ext fun x => (C.embed w).injective (by rw [C.decomposition_action,C.action])
    rintro _ ⟨g,rfl⟩
    exact LocalInertia.generate (C.lift w) (hf.base C) H inc mem g

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

