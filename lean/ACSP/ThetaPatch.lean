import ACSP.SchrodingerFull

/-!
# Generation of all test functions by cutting compact supports

Here the characters distinguish points even when they differ by a
sign. Local constancy gives a compact cover on which the target is
a scalar multiple of a generator.
-/
namespace ACSP.Theta
open Projection
variable {k X : Type} [Field k] [TopologicalSpace X]

private lemma restrict {W : Submodule k (X → k)}
    (sep : ∀ x y : X, x ≠ y → ∃ m, Acts W m ∧ m x ≠ m y)
    {g : X → k} (hg : g ∈ W) (cg : IsCompact (Function.support g))
    {U : Set X} (hU : IsClopen U) : U.indicator g ∈ W := by
  have e : U.indicator g = (Function.support g ∩ U).indicator g := by
    ext x
    by_cases hx : g x = 0
    · simp [Set.indicator,hx]
    · by_cases u : x ∈ U
      · rw [Set.indicator_of_mem u,Set.indicator_of_mem (show x ∈ Function.support g ∩ U from ⟨hx,u⟩)]
      · rw [Set.indicator_of_notMem u,Set.indicator_of_notMem
          (show x ∉ Function.support g ∩ U from fun h => u h.2)]
  rw [e]
  refine cut (cg.inter_right hU.1) (cg.inter_right hU.2.isClosed_compl) ?_ hg ?_
  · intro x hx y hy
    exact sep x y (fun e => hy.2 (e ▸ hx.2))
  · intro x hx
    by_cases h : x ∈ U
    · exact .inl ⟨hx,h⟩
    · exact .inr ⟨hx,h⟩

/-- If W contains a test function nonzero at each point of the
support of f, it contains f. The witness may depend on the point. -/
theorem patch {W : Submodule k (X → k)}
    (sep : ∀ x y : X, x ≠ y → ∃ m, Acts W m ∧ m x ≠ m y)
    {f : X → k} (lc : IsLocallyConstant f) (cf : IsCompact (Function.support f))
    (touch : ∀ x, f x ≠ 0 → ∃ g ∈ W, IsLocallyConstant g ∧
      IsCompact (Function.support g) ∧ g x ≠ 0) :
    f ∈ W := by
  let good (B : Set X) := ∃ U : Set X, IsClopen U ∧ B ⊆ U ∧
    ∀ V : Set X, IsClopen V → V ⊆ U → V.indicator f ∈ W
  have cover : good (Function.support f) := by
    refine cf.induction_on ?_ ?_ ?_ ?_
    · refine ⟨∅,isClopen_empty,Set.Subset.rfl,?_⟩
      intro V _ sub
      simp [Set.eq_empty_of_subset_empty sub]
      exact W.zero_mem
    · rintro s t h ⟨U,c,a,b⟩
      exact ⟨U,c,h.trans a,b⟩
    · rintro s t ⟨U,c,a,b⟩ ⟨V,d,e,h⟩
      refine ⟨U ∪ V,c.union d,
        Set.union_subset_union a e,?_⟩
      intro A Acl sub
      have m := b (A ∩ U) (Acl.inter c) Set.inter_subset_right
      have n := h (A \ U) (Acl.diff c) (fun _ hx => (sub hx.1).resolve_left hx.2)
      have eq : A.indicator f = (A ∩ U).indicator f + (A \ U).indicator f := by
        have dis : Disjoint (A ∩ U) (A \ U) :=
          Set.disjoint_sdiff_right.mono_left Set.inter_subset_right
        have eq := Set.indicator_union_of_disjoint dis f
        rw [Set.inter_union_sdiff] at eq
        exact eq
      rw [eq]
      exact W.add_mem m n
    · intro x hx
      obtain ⟨g,hg,lg,cg,nz⟩ := touch x hx
      let U := {t | f t = f x} ∩ {t | g t = g x}
      have cl : IsClopen U :=
        (lc.isClopen_fiber _).inter (lg.isClopen_fiber _)
      refine ⟨U,mem_nhdsWithin_of_mem_nhds (cl.2.mem_nhds ⟨rfl,rfl⟩),U,cl,
        Set.Subset.rfl,?_⟩
      intro V hV sub
      have eq : V.indicator f = (f x / g x) • V.indicator g := by
        ext t
        by_cases ht : t ∈ V
        · obtain ⟨a,b⟩ := sub ht
          change f t = f x at a
          change g t = g x at b
          rw [Pi.smul_apply, smul_eq_mul, Set.indicator_of_mem ht, Set.indicator_of_mem ht,
            a,b,div_mul_cancel₀ _ nz]
        simp [ht]
      rw [eq]
      exact W.smul_mem _ (restrict sep hg cg hV)
  obtain ⟨U,c,a,b⟩ := cover
  have eq : U.indicator f = f := by
    ext x
    by_cases h : x ∈ U
    · exact Set.indicator_of_mem h _
    · exact (Set.indicator_of_notMem h _).trans
        (by_contra fun ne => h (a (Ne.symm ne)))
  exact eq ▸ b U c Set.Subset.rfl

end ACSP.Theta
