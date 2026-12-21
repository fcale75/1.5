import ACSP.AdelicBox
import ACSP.CompactLevel
import ACSP.FiniteProjection

/-!
# Shrinking a product level on a finite set

Project the compact complement of a neighborhood of the limiting
product to the chosen coordinates. The projection misses the identity,
so a product of small open subgroups still misses it.
-/
namespace ACSP.LocalGroups.Box
open Topology Filter
noncomputable section
variable {ι : Type} {L : LocalGroups ι} (X : L.Box) (S : Set ι)

def limitLevel : Set L.H := {x | x ∈ X.level ∧ ∀ v ∈ S, x v = 1}

theorem limit_compact : IsCompact (X.limitLevel S) := by
  have e : X.limitLevel S = (X.level : Set L.H) ∩
      (L.project (Subtype.val : S → ι)) ⁻¹' {1} := by
    ext x
    exact and_congr_right fun _ =>
      ⟨fun h => funext fun v => h _ v.property,fun h v hv => congrFun h ⟨v,hv⟩⟩
  rw [e]
  exact X.level_compact.inter_right (isClosed_singleton.preimage (L.project_continuous _))

def refinements : Set (Subgroup L.H) :=
  {V | ∃ Y : L.Box, (∀ v ∉ S, Y.U v = X.U v) ∧ V = Y.level.toSubgroup}

theorem shrink (fin : S.Finite) (O : Set L.H) (op : IsOpen O) (sub : X.limitLevel S ⊆ O) :
    ∃ V ∈ X.refinements S, IsCompact (V : Set L.H) ∧ IsOpen (V : Set L.H) ∧ (V : Set L.H) ⊆ O := by
  classical
  let p := L.project (Subtype.val : S → ι)
  let D := p '' ((X.level : Set L.H) ∩ Oᶜ)
  have cp : IsCompact D := (X.level_compact.inter_right op.isClosed_compl).image
    (L.project_continuous _)
  have out : 1 ∉ D := by
    rintro ⟨x,⟨hx,no⟩,he⟩
    exact no (sub ⟨hx,fun v hv => congrFun he ⟨v,hv⟩⟩)
  have near : Dᶜ ∈ 𝓝 1 := cp.isClosed.isOpen_compl.mem_nhds out
  rw [nhds_pi,Filter.mem_pi] at near
  obtain ⟨T,_,U,n,small⟩ := near
  have pick (v : S) : ∃ K : OpenSubgroup (L.G v.val), IsCompact (K : Set (L.G v.val)) ∧
      (K : Set (L.G v.val)) ⊆ U v ∩ (X.U v.val : Set (L.G v.val)) := by
    have := L.locally_compact v.val
    exact ClassSet.compact_level (inter_mem (n v) ((X.U v.val).isOpen.mem_nhds (X.U v.val).one_mem))
  choose K compact inside using pick
  let Y : L.Box :=
    { U := fun v => if h : v ∈ S then K ⟨v,h⟩ else X.U v
      compact := fun v => by
        split
        · exact compact _
        exact X.compact _
      equal := by
        filter_upwards [fin.compl_mem_cofinite,X.equal] with v hv eq
        rw [dite_eq_right hv,eq] }
  have same (v : ι) (hv : v ∉ S) : Y.U v = X.U v := dite_eq_right hv
  refine ⟨Y.level.toSubgroup,⟨Y,same,rfl⟩,Y.level_compact,Y.level.isOpen,?_⟩
  intro x hx
  have onS (v : S) : x v.val ∈ U v ∩ (X.U v.val : Set (L.G v.val)) := by
    apply inside v
    exact (show Y.U v.val = K v from dite_eq_left v.property) ▸ hx v.val
  have hX : x ∈ X.level := by
    intro v
    by_cases e : v ∈ S
    · exact (onS ⟨v,e⟩).2
    rw [← same v e]
    exact hx v
  by_contra no
  exact small (show p x ∈ Set.pi T U from fun v _ => (onS v).1) ⟨_,⟨hX,no⟩,rfl⟩

end
end ACSP.LocalGroups.Box
