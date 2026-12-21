import ACSP.CechGluing
import Mathlib.Topology.Sheaves.Flasque

/-! # Extending sections while keeping them zero on earlier opens -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) (M : X.Modules)
    (D : Atlas X s o)

theorem flasque_extend [TopCat.Presheaf.IsFlasque M.presheaf]
    {U V : X.Opens} (h : V ≤ U) {ι : Type} (W : ι → X.Opens) (le : ∀ j, W j ≤ U)
    (x : Sections p M V)
    (zero : ∀ (j : ι) (A : X.Opens) (a : A ≤ V), A ≤ W j → restrict p M a x = 0) :
    ∃ y : Sections p M U, restrict p M h y = x ∧ ∀ j, restrict p M (le j) y = 0 := by
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf,M.isSheaf⟩
  let O : Option ι → X.Opens := fun i => i.elim V W
  let t : ∀ i, Γ(M,O i)
    | none => x
    | some _ => 0
  have compat : TopCat.Presheaf.IsCompatible M.presheaf O t := by
    intro i j
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j =>
        change restrict p M (inf_le_left : V ⊓ W j ≤ V) x = restrict p M inf_le_right 0
        rw [zero j _ _ inf_le_right,map_zero]
    | some i =>
      cases j with
      | none =>
        change restrict p M (inf_le_left : W i ⊓ V ≤ W i) 0 = restrict p M inf_le_right x
        rw [zero i _ _ inf_le_left,map_zero]
      | some j =>
        change restrict p M (inf_le_left : W i ⊓ W j ≤ W i) 0 = restrict p M inf_le_right 0
        rw [map_zero,map_zero]
  obtain ⟨z,hz,_⟩ := F.existsUnique_gluing O t compat
  have b : iSup O ≤ U := iSup_le (by rintro (_|i); exact h; exact le i)
  obtain ⟨y,hy⟩ := (AddCommGrpCat.epi_iff_surjective
    (M.presheaf.map (homOfLE b).op)).mp inferInstance z
  have eq (i : Option ι) : restrict p M ((le_iSup O i).trans b) y = t i := by
    rw [← restrict_trans]
    change restrict p M _ (M.presheaf.map (homOfLE b).op y) = _
    rw [hy]
    exact hz i
  exact ⟨y,eq none,fun i => eq (some i)⟩

theorem region_at {i : X} {J : Finset X} (h : i ∈ J) : region D J ≤ D.U i :=
  iInf_le (fun j : J => D.U j.val) ⟨i,h⟩

theorem region_insert_le {i : X} {J : Finset X} {W : X.Opens}
    (a : W ≤ region D J) (b : W ≤ D.U i) : W ≤ region D (insert i J) := by
  apply le_iInf
  intro j
  rcases Finset.mem_insert.mp j.property with h|h
  · change W ≤ D.U j.val
    rwa [h]
  exact a.trans (region_at D h)

def vanishesAt {n : ℕ} (c : group p M D n) (i : X) : Prop :=
  ∀ (J : indices D n) (W : X.Opens) (a : W ≤ region D J.val), W ≤ D.U i →
    restrict p M a (c J) = 0

theorem vanishesAt.read {n : ℕ} {c : group p M D n} {i : X}
    (h : vanishesAt p M D c i) (J : Finset X) (W : X.Opens)
    (a : W ≤ region D J) (b : W ≤ D.U i) :
    restrict p M a (readAt p M D n J c) = 0 := by
  unfold readAt
  split
  · next v => exact h ⟨J,v⟩ W a b
  · exact map_zero _

end
end ACSP.Inversion.ProjectivePair.Cech
