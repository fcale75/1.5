import ACSP.CechDifferential
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # The kernel in degree zero consists of global sections -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) (M : X.Modules)
    (D : Atlas X s o)

set_option maxHeartbeats 800000

theorem cover : (⊤ : X.Opens) ≤ ⨆ J : indices D 0, region D J.val := by
  intro z _
  obtain ⟨i,hi,hz⟩ := D.covers z
  let J : indices D 0 := ⟨{i},Finset.singleton_subset_iff.mpr hi,Finset.card_singleton _⟩
  apply Opens.mem_iSup.mpr
  refine ⟨J,?_⟩
  change z ∈ ((⨅ j : ({i} : Finset X), D.U j.val : X.Opens) : Set X)
  rw [Opens.coe_iInf,Set.mem_iInter]
  exact fun j => (Finset.mem_singleton.mp j.property).symm ▸ hz

theorem restrict_read {n : ℕ} (c : group p M D n) {W : X.Opens}
    {J : Finset X} (h : W ≤ region D J) (K : indices D n)
    (g : W ≤ region D K.val) (e : J = K.val) :
    restrict p M h (readAt p M D n J c) = restrict p M g (c K) := by
  subst J
  rw [readAt,dite_eq_left K.property]
  rfl

variable [CharP k 2]

theorem agree (c : group p M D 0) (hc : d p M D 0 c = 0)
    (J K : indices D 0) {W : X.Opens} (hJ : W ≤ region D J.val) (hK : W ≤ region D K.val) :
    restrict p M hJ (c J) = restrict p M hK (c K) := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp J.property.2
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp K.property.2
  by_cases eq : i = j
  · have e : J = K := Subtype.ext (hi.trans (eq ▸ hj.symm))
    subst K
    rfl
  have sub : ({i,j} : Finset X) ⊆ D.I := by
    apply Finset.insert_subset_iff.mpr
    exact ⟨J.property.1 (by rw [hi]; simp),hj ▸ K.property.1⟩
  let L : indices D 1 := ⟨{i,j},sub,by simp [eq]⟩
  have le : W ≤ region D L.val := by
    refine le_iInf fun a => ?_
    have mem : a.val = i ∨ a.val = j := by simpa only [L,Finset.mem_insert,Finset.mem_singleton] using a.property
    rcases mem with e|e
    · exact hJ.trans (iInf_le (fun b : J.val => D.U b.val)
        ⟨a.val,by rw [hi,e]; simp⟩)
    · exact hK.trans (iInf_le (fun b : K.val => D.U b.val)
        ⟨a.val,by rw [hj,e]; simp⟩)
  have e := congrFun hc L
  rw [d_apply] at e
  change ∑ a ∈ ({i,j} : Finset X), _ = (0 : term p M D L.val) at e
  rw [Finset.sum_insert (by simpa using eq : i ∉ ({j} : Finset X)),Finset.sum_singleton] at e
  have g := congrArg (restrict p M le) e
  simp only [map_add,res,restrict_trans,map_zero] at g
  rw [restrict_read p M D c _ K hK (by simp [L,hj,eq]),
    restrict_read p M D c _ J hJ (by rw [hi]; ext b; simp [L]; grind)] at g
  exact (add_left_cancel (g.trans (Cover.twice (k := k) (restrict p M hK (c K))).symm))

theorem glue (c : group p M D 0) (hc : d p M D 0 c = 0) :
    ∃ z : Γ(M,⊤), ∀ J : indices D 0, restrict p M (show region D J.val ≤ ⊤ from le_top) z = c J := by
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf,M.isSheaf⟩
  exact (F.existsUnique_gluing' (fun J : indices D 0 => region D J.val) ⊤
    (fun _ => homOfLE le_top) (cover D) c
    (fun i j => agree p M D c hc i j inf_le_left inf_le_right)).exists

theorem injective (vanish : Subsingleton Γ(M,⊤)) :
    Function.Injective (d p M D 0) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  obtain ⟨z,hz⟩ := glue p M D c hc
  funext J
  rw [← hz,Subsingleton.elim z 0,map_zero]
  rfl

end
end ACSP.Inversion.ProjectivePair.Cech
