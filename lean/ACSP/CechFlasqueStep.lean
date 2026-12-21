import ACSP.CechInsertVertex

/-! # Killing a cocycle on one further open without changing it on the others -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) (M : X.Modules)
    (D : Atlas X s o)

variable {n : ℕ} {i : X} {S : Finset X}

theorem vanishesAt.differential {c : group p M D n} (h : vanishesAt p M D c i) :
    vanishesAt p M D (d p M D n c) i := by
  intro J W a b
  rw [entry_sum]
  exact Finset.sum_eq_zero (fun _ _ => vanishesAt.read p M D h _ _ _ b)

theorem vanishesAt.sub {c b : group p M D n} (hc : vanishesAt p M D c i)
    (hb : vanishesAt p M D b i) : vanishesAt p M D (c-b) i := by
  intro J W a l
  rw [Pi.sub_apply,map_sub,hc J W a l,hb J W a l,sub_zero]

theorem extend_vertex [TopCat.Presheaf.IsFlasque M.presheaf] (i : X)
    (c : group p M D (n+1)) (zero : ∀ j ∈ S, vanishesAt p M D c j) :
    ∃ b : group p M D n, (∀ j ∈ S, vanishesAt p M D b j) ∧
      ∀ (J : indices D n) (W : X.Opens) (a : W ≤ region D J.val) (l : W ≤ D.U i),
        restrict p M a (b J) = entry p M D c (insert i J.val) (region_insert_le D a l) := by
  let V (J : indices D n) (j : S) := region D J.val ⊓ D.U j.val
  have e (J : indices D n) := flasque_extend p M
    (region_anti D (Finset.subset_insert i J.val)) (V J) (fun _ => inf_le_left)
    (readAt p M D (n+1) (insert i J.val) c) (fun j W a l =>
      vanishesAt.read p M D (zero _ j.property) _ W a (l.trans inf_le_right))
  choose b hb hz using e
  refine ⟨b,?_,?_⟩
  · intro j hj J W a l
    have le : W ≤ V J ⟨j,hj⟩ := le_inf a l
    have t := congrArg (restrict p M le) (hz J ⟨j,hj⟩)
    rw [restrict_trans,map_zero] at t
    exact t
  intro J W a l
  unfold entry
  rw [← hb,restrict_trans]

theorem kill_vertex [TopCat.Presheaf.IsFlasque M.presheaf] [CharP k 2]
    (hi : i ∈ D.I) (c : group p M D (n+1)) (hc : d p M D (n+1) c = 0)
    (zero : ∀ j ∈ S, vanishesAt p M D c j) :
    ∃ b : group p M D n, ∀ j ∈ insert i S, vanishesAt p M D (c - d p M D n b) j := by
  obtain ⟨b,hb,step⟩ := extend_vertex p M D i c zero
  refine ⟨b,fun j hj => ?_⟩
  rcases Finset.mem_insert.mp hj with rfl|old
  · intro J W a l
    rw [Pi.sub_apply,map_sub,sub_eq_zero,entry_sum]
    refine (insert_cocycle p M D c hc J hi a l).symm.trans ?_
    apply Finset.sum_congr rfl
    intro r hr
    let K : indices D n := ⟨J.val.erase r,(Finset.erase_subset r _).trans J.property.1,by
      rw [Finset.card_erase_of_mem hr,J.property.2]; omega⟩
    let a' := a.trans (region_anti D (Finset.erase_subset r J.val))
    exact (step K W a' l).symm.trans (entry_val p M D b K a').symm
  exact vanishesAt.sub p M D (zero _ old) (vanishesAt.differential p M D (hb _ old))

end
end ACSP.Inversion.ProjectivePair.Cech
