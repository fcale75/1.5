import ACSP.FiniteOrbitsModulo
import ACSP.IsometryFiniteImages

/-! # No continuous finite image of the adelic stabilizer -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain
noncomputable section


theorem trivial_on_closure {R G ι : Type} [Group R] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {L : LocalGroups ι}
    (ρ : R →* G) (S : Subgroup R) (i : L.H →* G) (ct : Continuous i)
    (trivial : NoFiniteImages L)
    (left : i.range ≤ adelic ρ S) (right : S.map ρ ≤ i.range)
    {A : Type} [Group A] [Finite A] (f : adelic ρ S →* A)
    (cl : IsClosed (f.ker : Set (adelic ρ S))) (x : adelic ρ S) : f x = 1 := by
  let j := i.codRestrict (adelic ρ S) (fun y => left ⟨y,rfl⟩)
  have cj : Continuous j := ct.subtype_mk _
  apply MonoidHom.mem_ker.mp
  refine (diagonal_dense ρ S).induction_on x cl ?_
  intro g
  obtain ⟨a,ha⟩ := right (show ρ g.val ∈ S.map ρ from ⟨_,g.property,rfl⟩)
  rw [← show j a = diagonal ρ S g from Subtype.ext ha]
  exact trivial.trivial (f.comp j) (cl.preimage cj) a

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
theorem stabilizer_no_finite_image (norm : B.NormTheorem) (dense : DenseRange ((S).diagonal s)) :
    ∀ {Y : Type} [Group Y] [Finite Y] (f : (A) →* Y),
      IsClosed (f.ker : Set (A)) → ∀ x, f x = 1 := by
  let R := T.relabel axes
  let r := T.relabel_standard axes std
  let i := (S).inclusion R (s) r
  intro Y _ _ f cl x
  refine trivial_on_closure _ _ i.hom i.continuous
    (FiniteIsometries.no_finite_images B (firstTwo d) norm) ?_ ?_ f cl x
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

