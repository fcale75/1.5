import ACSP.ImageDensity

/-! # Choosing distinct representatives of a finite list of Frobenius classes -/
namespace ACSP.Counting
open Filter Topology
open scoped Classical
noncomputable section
variable {Q G A H : Type} [Group G] [Group A] [Group H]


/-- Repeated targets are allowed. Each is met outside all the previously
chosen places. -/
theorem distinct_choices {I : Type} [Nonempty I] [Finite I] {P : I → Q → Prop}
    (fresh : ∀ i (S : Set Q), S.Finite → ∃ q ∉ S, P i q) :
    ∃ e : I ↪ Q, ∀ i, P i (e i) := by
  have aux (T : Set I) (fin : T.Finite) :
      ∃ f : I → Q, T.InjOn f ∧ ∀ i ∈ T, P i (f i) := by
    induction T,fin using Set.Finite.induction_on with
    | empty =>
      obtain ⟨i⟩ := ‹Nonempty I›
      obtain ⟨q,_⟩ := fresh i ∅ Set.finite_empty
      exact ⟨fun _ => q,by simp⟩
    | @insert i T ni fin ih =>
      obtain ⟨f,inj,h⟩ := ih
      obtain ⟨q,ne,pq⟩ := fresh i _ (fin.image f)
      let g := Function.update f i q
      have old (j) (hj : j ∈ T) : g j = f j := Function.update_of_ne
        (show j ≠ i from fun e => ni (e ▸ hj)) q f
      have new : g i = q := Function.update_self _ _ _
      refine ⟨g,(Set.injOn_insert ni).mpr ⟨?_,?_⟩,?_⟩
      · intro j hj k hk e
        rw [old j hj,old k hk] at e
        exact inj hj hk e
      · rintro ⟨j,hj,e⟩
        rw [old j hj,new] at e
        exact ne ⟨j,hj,e⟩
      · intro j hj
        rcases Set.mem_insert_iff.mp hj with rfl|hj
        · rwa [new]
        rw [old j hj]
        exact h j hj
  obtain ⟨f,inj,h⟩ := aux Set.univ (Set.finite_univ)
  exact ⟨⟨f,Set.injOn_univ.mp inj⟩,fun i => h i (Set.mem_univ _)⟩

end
end ACSP.Counting
