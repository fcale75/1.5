import ACSP.AdelicGroups
import ACSP.HeckePlace

/-!
# Full local factors at all but finitely many places

An open subgroup contains the integral group at almost every place.
For a compact subgroup the reverse inclusion holds for the projections.
No product decomposition of the original level is required.
-/
namespace ACSP.LocalGroups
open Topology Filter RestrictedProduct ClassSet
noncomputable section
variable {ι : Type} (L : LocalGroups ι)

theorem contains_integral {U : Set L.H} (op : IsOpen U) (one : 1 ∈ U) :
    ∀ᶠ v in cofinite, ∀ g ∈ L.K v, (L.factor v).incl g ∈ U := by
  let A := fun v => (L.K v : Set (L.G v))
  let f := structureMap L.G A cofinite
  let z : ∀ v, A v := fun v => ⟨1,(L.K v).one_mem⟩
  have co : Continuous f := isEmbedding_structureMap.continuous
  obtain ⟨S,D,h,sub⟩ := isOpen_pi_iff.mp (op.preimage co) z one
  filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv
  intro g hg
  let x := (L.factor v).incl g
  have all (w : ι) : x w ∈ A w := by
    change (L.factor w).proj ((L.factor v).incl g) ∈ L.K w
    by_cases e : w = v
    · subst w
      rwa [(L.factor v).left]
    rw [L.disjoint e]
    exact (L.K w).one_mem
  let y : ∀ w, A w := fun w => ⟨x w,all w⟩
  suffices y ∈ (S : Set ι).pi D from sub this
  intro w hw
  have ne : w ≠ v := by rintro rfl; exact hv hw
  have eq : y w = z w := Subtype.ext (L.disjoint ne g)
  rw [eq]
  exact (h w hw).2

theorem compact_integral {C : Set L.H} (cp : IsCompact C) :
    ∀ᶠ v in cofinite, ∀ x ∈ C, x v ∈ L.K v := by
  let W (x : L.H) := {y : L.H | ∀ v, x v ∈ L.K v → y v ∈ L.K v}
  have op (x) : IsOpen (W x) :=
    isOpen_forall_imp_mem (R := L.G) (A := fun v => (L.K v : Set _))
      (fun v => (L.K v).isOpen) (p := fun v => x v ∈ L.K v)
  obtain ⟨S,_,sub⟩ := cp.elim_nhds_subcover W fun x _ =>
    (op x).mem_nhds (fun _ => id)
  filter_upwards [(eventually_all_finite S.finite_toSet).mpr
    (fun x _ => x.eventually)] with v hv
  intro y hy
  obtain ⟨x,hx,h⟩ := Set.mem_iUnion₂.mp (sub hy)
  exact h v (hv x hx)

structure Full (U : OpenSubgroup L.H) (v : ι) : Prop where
  proj : ∀ x ∈ U, x v ∈ L.K v
  incl : ∀ g ∈ L.K v, (L.factor v).incl g ∈ U

theorem full (U : OpenSubgroup L.H) (cp : IsCompact (U : Set L.H)) :
    ∀ᶠ v in cofinite, L.Full U v := by
  filter_upwards [L.compact_integral cp,L.contains_integral U.isOpen U.one_mem] with v hi ho
  exact ⟨hi,ho⟩

def Full.hecke {L : LocalGroups ι} {U : OpenSubgroup L.H} {v : ι} (h : L.Full U v)
    (cp : IsCompact (U : Set L.H)) (a : L.G v) : HeckePlace U.toSubgroup where
  L := L.G v
  v := L.factor v
  a := a
  level x hx := h.incl _ (h.proj x hx)
  compact := cp
  op := U.isOpen

end
end ACSP.LocalGroups
