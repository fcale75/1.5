import ACSP.EvaluationAction
import ACSP.OddInjection

/-!
# From coherent classes to characters on the tower

The fixed-level hypothesis is only about the action on the quotient
of the evaluation sequence. The map on the tower is constructed here.
Equality of classes implies equality of the characters after any
common refinement, including restriction to the level supported at two.
-/
namespace ACSP.Inversion.Action
open Arithmetic Kernel Filter Topology
noncomputable section
variable {R G k M Z Y : Type} [Group R] [Group G] [Field k] [AddCommGroup M] [Module k M]
    [AddCommGroup Z] [Module k Z] [AddCommGroup Y] [Module k Y]
    {D : Evaluation k M Z} {A : Action D R} [TopologicalSpace G] [IsTopologicalGroup G]
    {ρ : R →* G} {U : OpenSubgroup G} {L W : Subgroup G}

structure Level (A : Action D R) (ρ : R →* G) (U : OpenSubgroup G) (W : Subgroup G)
    (z : Z) : Prop where
  op : IsOpen (W : Set G)
  le : W ≤ U.toSubgroup
  inside : W.comap ρ ≤ A.Δ
  fix : ∀ g : W.comap ρ, A.classes (Subgroup.inclusion inside g) z = z

def Realizes (A : Action D R) (ρ : R →* G) (U : OpenSubgroup G) (z : Z)
    (f : V (L.comap (p ρ U)) k) : Prop :=
  Represents (j ρ U) f (fun g => A.value g z)

theorem Realizes.unique {f g : V (L.comap (p ρ U)) k} {z : Z}
    (a : A.Realizes ρ U z f) (b : A.Realizes ρ U z g) : f = g :=
  Represents.unique (rational_dense _ _) a b

theorem Realizes.deeper {f : V (W.comap (p ρ U)) k} {z : Z}
    (a : A.Realizes ρ U z f) (le : L ≤ W) :
    A.Realizes ρ U z (OddTower.deeper (p ρ U) k le f) :=
  fun x => a ⟨x.val,le x.property⟩

theorem Realizes.agree {L' : Subgroup G} {f : V (W.comap (p ρ U)) k}
    {g : V (L'.comap (p ρ U)) k} {z : Z}
    (a : A.Realizes ρ U z f) (b : A.Realizes ρ U z g) (le : L ≤ W) (le' : L ≤ L') :
    OddTower.deeper (p ρ U) k le f = OddTower.deeper (p ρ U) k le' g :=
  (a.deeper le).unique (b.deeper le')

theorem Realizes.value {f : V (W.comap (p ρ U)) k} {z : Z} (a : A.Realizes ρ U z f)
    (g : R) (hg : ρ g ∈ W) : f.val ⟨j ρ U g,hg⟩ = A.value g z := by
  have h := a ⟨j ρ U g,hg⟩
  obtain ⟨s,hs,sub⟩ := h
  exact (sub (show j ρ U g ∈ s from mem_of_mem_nhds hs)).symm

variable [TotallyDisconnectedSpace G] [Group.FG (lattice ρ U)] [CharP k 2]

theorem Level.exists_character (cp : IsCompact (U : Set G)) {z : Z}
    (h : A.Level ρ U W z) : ∃ f : V (W.comap (p ρ U)) k, A.Realizes ρ U z f := by
  obtain ⟨f,eq⟩ := extend_level_character cp h.op h.le (A.character _ h.inside z h.fix)
  exact ⟨f,represents_on (j ρ U) (h.op.preimage (projection_continuous _ _))
    le_rfl f (fun g hg => (eq ⟨g,hg⟩).symm)⟩

theorem theta (cp : IsCompact (U : Set G)) (F : Y →ₗ[k] Z)
    (levels : ∀ y, ∃ W, L ≤ W ∧ A.Level ρ U W (F y)) :
    ∃ T : Y →ₗ[k] V (L.comap (p ρ U)) k, ∀ y, A.Realizes ρ U (F y) (T y) := by
  apply linear_limit (fun g => (A.value g).comp F) (rational_dense _ _)
  intro y
  obtain ⟨W,le,h⟩ := levels y
  obtain ⟨f,hf⟩ := h.exists_character cp
  exact ⟨_,hf.deeper le⟩

end
end ACSP.Inversion.Action
