import ACSP.CocycleFibers
import ACSP.RationalSplitting

/-!
# Transgression for the arithmetic completion

The only cohomological input is the order of the kernel of restriction
for continuous cocycles. The rational subgroup is assumed perfect.
-/
namespace ACSP.Arithmetic
open Kernel Topology
attribute [local instance] Kernel.conjugation
noncomputable section
variable {R G : Type} [Group R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G] [Group.IsPerfect R]
    (ρ : R →* G) (U : OpenSubgroup G) (cp : IsCompact (U : Set G))
    (dense : DenseRange ρ) (size : Nat.card (Meta ρ) = 2)

def transgression (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (size : Nat.card (Meta ρ) = 2) : Transgression (p ρ U) (Meta ρ) := by
  have ct : Continuous (p ρ U) := projection_continuous _ _
  have onto := (properties ρ U cp dense).1
  have op := (properties ρ U cp dense).2.1
  have : CompactSpace (p ρ U).ker := isCompact_iff_compactSpace.mp
    ((compact ρ U cp).of_isClosed_subset (isClosed_singleton.preimage ct)
      (fun x hx => show p ρ U x ∈ U by rw [MonoidHom.mem_ker.mp hx]; exact U.one_mem))
  have exists_b := cocycle_of_character (ρ := ρ) (j ρ U) (fun _ => rfl)
    ct op onto (level ρ U) (level_open ρ U) (compact ρ U cp)
  let b := fun f => (exists_b f).choose
  have hb (f) : Transgressed (p ρ U) f (b f) := (exists_b f).choose_spec
  refine ⟨fun f => metaClass ρ (b f),?_,fun f g => Transgressed.fiber ct (hb f) (hb g)⟩
  intro m
  obtain ⟨d,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries ρ) m
  obtain ⟨t,c,h⟩ := arithmetic_splitting ρ U cp size d
  obtain ⟨f,hf⟩ := character_of_splitting (p ρ U) d t c h
  exact ⟨f,Transgressed.unique (op.isQuotientMap ct onto) (hb f) hf⟩

include cp dense size in
theorem circle_order :
    (circleCharacters (GroupOf ρ U) (p ρ U).ker).ncard = 2 :=
  (transgression ρ U cp dense size).count (j ρ U) (rational_dense _ _) size

end
end ACSP.Arithmetic
