import ACSP.DihedralTorsionLevel

/-! # Conjugation extends from a rational identity of integral matrices

Both sides are integral, so one can work in the endomorphisms of
the full lattice. The injectivity needed here is right cancellation
of the isogeny, not invertibility over the integers.
-/
namespace ACSP.Arithmetic.Dihedral
open Levels Principal
noncomputable section
variable {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {q : Hat Γ →* G} {J : Subgroup Γ} {b : J →* Γ}
variable {X : Type} [Monoid X] [TopologicalSpace X] [T2Space X]

structure IntegralIsogeny (q : Hat Γ →* G) (J : Subgroup Γ) (b : J →* Γ)
    (X : Type) [Monoid X] [TopologicalSpace X] where
  cont : Continuous q
  onto : Function.Surjective q
  mat : G →* X
  β : X
  left : Continuous (fun g => mat g * β)
  right : Continuous (fun g => β * mat g)
  cancel : Function.Injective (fun g => mat g * β)
  square : ∀ x : J, mat (q (inclusion Γ (b x))) * β = β * mat (q (inclusion Γ x.val))

namespace IntegralIsogeny
variable (A : IntegralIsogeny q J b X) (U : OpenSubgroup G)
    (level : ∀ x, x ∈ J ↔ q (inclusion Γ x) ∈ U)

include A in
omit [IsTopologicalGroup G] [T2Space X] in
theorem compact : CompactSpace G :=
  isCompact_univ_iff.mp (by rw [← Set.range_eq_univ.mpr A.onto]; exact isCompact_range A.cont)

include level in
omit [IsTopologicalGroup G] in
theorem exists_conjugate (x : U.toSubgroup) : ∃ y, A.mat y * A.β = A.β * A.mat x.val := by
  have := A.compact
  let S := Set.range (fun g => A.mat g * A.β)
  change A.β * A.mat x.val ∈ S
  by_contra bad
  have op : IsOpen (Sᶜ : Set X) := (isCompact_range A.left).isClosed.isOpen_compl
  obtain ⟨z,hz⟩ := A.onto x.val
  obtain ⟨g,hg,ne⟩ := (inclusion_dense Γ).exists_mem_open
    ((U.isOpen.inter (op.preimage A.right)).preimage A.cont)
    ⟨z,show q z ∈ U by rw [hz]; exact x.property,
      show A.β * A.mat (q z) ∉ S by rwa [hz]⟩
  exact ne ⟨_,A.square ⟨g,(level g).mpr hg⟩⟩

def other : U.toSubgroup →* G :=
  MonoidHom.mk' (fun x => (A.exists_conjugate U level x).choose) (by
    intro x y
    apply A.cancel
    dsimp only
    rw [(A.exists_conjugate U level _).choose_spec,map_mul,Subgroup.coe_mul,map_mul,
      mul_assoc,(A.exists_conjugate U level _).choose_spec,← mul_assoc _ A.β,
      (A.exists_conjugate U level _).choose_spec,mul_assoc])

omit [IsTopologicalGroup G] in
theorem relation (x : U.toSubgroup) : A.mat (A.other U level x) * A.β = A.β * A.mat x.val :=
  (A.exists_conjugate U level x).choose_spec

def comparison : IsogenyLevel q J b where
  continuous := A.cont
  U := U
  conjugate := A.other U level
  cont := by
    have := A.compact
    apply (A.left.isClosedEmbedding A.cancel).isEmbedding.continuous_iff.mpr
    have h : (fun g => A.mat g * A.β) ∘ (A.other U level) =
        (fun g => A.β * A.mat g) ∘ (fun z : U.toSubgroup => z.val) :=
      funext (A.relation U level)
    rw [h]
    exact A.right.comp continuous_subtype_val
  common := level
  equiv := by
    intro x
    apply A.cancel
    exact (A.square x).trans (A.relation U level ⟨_,(level _).mp x.property⟩).symm

end IntegralIsogeny
end
end ACSP.Arithmetic.Dihedral
