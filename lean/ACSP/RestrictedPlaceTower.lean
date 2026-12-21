import ACSP.ShrinkingCharacters
import ACSP.KernelAllLevels

/-! # Restrict a single-place tower to a smaller initial compact open

The projection at the chosen place may have smaller image. Its
kernel on the new group is the intersection with the previous
kernel. At each finite stage one intersects the original level with
the smaller group. -/
namespace ACSP.Arithmetic.RestrictedPlace
open Levels Kernel OddTower
noncomputable section
variable {G K : Type} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
    {U W : OpenSubgroup G} (w : U.toSubgroup →* K) (le : W ≤ U)

def into (le : W ≤ U) : W.toSubgroup →* U.toSubgroup :=
  Subgroup.inclusion (show W.toSubgroup ≤ U.toSubgroup from le)

abbrev image (le : W ≤ U) := (w.comp (into le)).range

def toImage (le : W ≤ U) : W.toSubgroup →* image w le :=
  (w.comp (into le)).rangeRestrict

theorem continuous (ct : Continuous w) :
    Continuous (toImage w le) :=
  (ct.comp (continuous_subtype_val.subtype_mk (fun x : W => le x.property))).subtype_mk _

omit [TopologicalSpace K] in
theorem onto : Function.Surjective (toImage w le) :=
  MonoidHom.rangeRestrict_surjective _

omit [TopologicalSpace K] in
theorem outside_sub : outside W (toImage w le) ≤ outside U w := by
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨into le a,congrArg Subtype.val (MonoidHom.mem_ker.mp ha),rfl⟩

omit [TopologicalSpace K] in
theorem commute {H : Subgroup G} (c : ∀ g ∈ H, ∀ u ∈ outside U w, Commute g u) :
    ∀ g ∈ H, ∀ u ∈ outside W (toImage w le), Commute g u :=
  fun g hg u hu => c g hg u (outside_sub w le hu)

def chain (le : W ≤ U) (T : Chain K) : Chain (image w le) where
  U n := OpenSubgroup.comap (image w le).subtype continuous_subtype_val (T.U n)
  anti := fun _ _ h => Subgroup.comap_mono (T.anti h)
  sep x ne := T.sep x.val (fun h => ne (Subtype.ext h))

variable {R : Type} [Group R] [IsTopologicalGroup G] [TotallyDisconnectedSpace G]
    (ρ : R →* G) (cp : IsCompact (U : Set G)) (cw : IsCompact (W : Set G))

theorem member (T : Chain K) (n : ℕ) (g : lattice ρ W) :
    g ∈ GroupAt (inclusion (lattice ρ W)) (atPlace ρ W cw (toImage w le))
      (OrderDual.toDual ((chain w le T).U n)) ↔
    (⟨g.val,le g.property⟩ : lattice ρ U) ∈ GroupAt (inclusion (lattice ρ U))
      (atPlace ρ U cp w) (OrderDual.toDual (T.U n)) := by
  change toImage w le (congruence ρ W cw (inclusion _ g)) ∈ (chain w le T).U n ↔
    w (congruence ρ U cp (inclusion _ ⟨g.val,le g.property⟩)) ∈ T.U n
  rw [congruence_apply,congruence_apply]
  rfl

end
end ACSP.Arithmetic.RestrictedPlace
