import ACSP.FiniteIsometryPerfect
import ACSP.StrongStabilizer

/-!
# The closure of the stabilizer of the last vector

The inclusion of the group on the first two coordinates has dense
image in the adelic closure of the stabilizer. Thus its commutators
are dense there, including when the group is anisotropic over F.
-/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain
noncomputable section

theorem dense_commutator_image {R G H : Type} [Group R] [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G]
    (ρ : R →* G) (S : Subgroup R) (i : H →* G) (ct : Continuous i)
    (dense : Dense (commutator H : Set H))
    (left : i.range ≤ adelic ρ S) (right : S.map ρ ≤ i.range) :
    Dense (commutator (adelic ρ S) : Set (adelic ρ S)) := by
  let f := i.codRestrict (adelic ρ S) (fun x => left ⟨x,rfl⟩)
  have cf : Continuous f := ct.subtype_mk _
  have sub : (commutator H).map f ≤ commutator (adelic ρ S) := by
    rw [commutator_def,Subgroup.map_commutator,commutator_def]
    exact Subgroup.commutator_mono le_top le_top
  intro x
  refine (diagonal_dense ρ S).induction_on x isClosed_closure ?_
  intro g
  obtain ⟨a,ha⟩ := right (show ρ g.val ∈ S.map ρ from ⟨_,g.property,rfl⟩)
  rw [← show f a = diagonal ρ S g from Subtype.ext ha]
  have h : (commutator H : Set H) ⊆
      f ⁻¹' closure (commutator (adelic ρ S) : Set (adelic ρ S)) :=
    fun y hy => subset_closure (sub ⟨y,hy,rfl⟩)
  exact closure_minimal h (isClosed_closure.preimage cf) (dense a)

attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {M : LocalGroups (HeightOneSpectrum (𝓞 F))}

namespace IsometryFactors
variable (T : IsometryFactors B d M) (std : T.standard)
local notation "S" => FiniteIsometries.factors B (firstTwo d)
local notation "s" => FiniteIsometries.standard B (firstTwo d)
local notation "A" => adelic (T.diagonal std) (B.stabilizer d)

set_option maxHeartbeats 950000 in
theorem stabilizer_commutator (norm : B.NormTheorem) (dense : DenseRange ((S).diagonal s)) :
    Dense (commutator A : Set A) := by
  let R := T.relabel axes
  let r := T.relabel_standard axes std
  let i := (S).inclusion R (s) r
  apply dense_commutator_image _ _ i.hom i.continuous
    (FiniteIsometries.dense_commutator B (firstTwo d) norm)
  · rintro _ ⟨a,rfl⟩
    refine dense.induction_on a ((Subgroup.isClosed_topologicalClosure _).preimage i.continuous) ?_
    intro g
    apply (Subgroup.le_topologicalClosure _)
    let h := (B.reindex d axes).symm (B.block (d ∘ axes) g)
    have e : B.reindex d axes h = B.block (d ∘ axes) g := (B.reindex d axes).apply_symm_apply _
    refine ⟨h,(B.axis_range d h).mp ⟨g,e.symm⟩,?_⟩
    rw [← T.relabel_diagonal axes std h,e]
    exact ((S).diagonal_block R (s) r g).symm
  rintro _ ⟨h,hh,rfl⟩
  obtain ⟨g,hg⟩ := (B.axis_range d h).mpr hh
  refine ⟨(S).diagonal s g,?_⟩
  rw [← T.relabel_diagonal axes std h,← hg]
  exact (S).diagonal_block R (s) r g

end IsometryFactors
end
end ACSP.Arithmetic
