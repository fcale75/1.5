import ACSP.Axis
import ACSP.TwoMarks

/-!
# Generation of the even model by a single vector

In Lemma 4.8 any vector nonzero at the origin generates the even model
provided dilations are available. For the simple submodule of Lemma 3.3
the same argument applies on the complement of the origin.
-/

namespace ACSP.Generation
open Axis Projection
variable {X k : Type*} [AddCommGroup X] [TopologicalSpace X] [Field k]

def Separates (W : Submodule k (X → k)) : Prop :=
  ∀ x y : X, x ≠ y → x ≠ -y → ∃ m, Acts W m ∧ m x ≠ m y

private def SymmOpen (U : Set X) : Prop := IsClopen U ∧ ∀ x, -x ∈ U ↔ x ∈ U

private lemma restrict_symm {W : Submodule k (X → k)} (sep : Separates W)
    {g : X → k} (hg : g ∈ W) (cg : IsCompact (Function.support g))
    {U : Set X} (hU : SymmOpen U) : U.indicator g ∈ W := by
  have e : U.indicator g = (Function.support g ∩ U).indicator g := by
    ext x
    by_cases hx : g x = 0
    · simp [Set.indicator,hx]
    · by_cases u : x ∈ U
      · rw [Set.indicator_of_mem u,Set.indicator_of_mem (show x ∈ Function.support g ∩ U from ⟨hx,u⟩)]
      · rw [Set.indicator_of_notMem u,Set.indicator_of_notMem
          (show x ∉ Function.support g ∩ U from fun h => u h.2)]
  rw [e]
  refine cut (cg.inter_right hU.1.1) (cg.inter_right hU.1.2.isClosed_compl) ?_ hg ?_
  · intro x hx y hy
    exact sep x y (fun e => hy.2 (e ▸ hx.2))
      (fun e => hy.2 ((hU.2 y).mp (e ▸ hx.2)))
  · intro x hx
    by_cases h : x ∈ U
    · exact .inl ⟨hx,h⟩
    · exact .inr ⟨hx,h⟩

/-- If W contains an even test function nonzero at each point of the
support of f, it contains f. The witness may depend on the point. -/
theorem patch {W : Submodule k (X → k)} (sep : Separates W)
    {f : X → k} (lc : IsLocallyConstant f) (cf : IsCompact (Function.support f))
    (even : ∀ x, f (-x) = f x)
    (touch : ∀ x, f x ≠ 0 → ∃ g ∈ W, IsLocallyConstant g ∧
      IsCompact (Function.support g) ∧ (∀ t, g (-t) = g t) ∧ g x ≠ 0) :
    f ∈ W := by
  let good (B : Set X) := ∃ U : Set X, SymmOpen U ∧ B ⊆ U ∧
    ∀ V : Set X, SymmOpen V → V ⊆ U → V.indicator f ∈ W
  have cover : good (Function.support f) := by
    refine cf.induction_on ?_ ?_ ?_ ?_
    · refine ⟨∅,⟨isClopen_empty,by simp⟩,Set.Subset.rfl,?_⟩
      intro V _ sub
      simp [Set.eq_empty_of_subset_empty sub]
      exact W.zero_mem
    · rintro s t h ⟨U,c,a,b⟩
      exact ⟨U,c,h.trans a,b⟩
    · rintro s t ⟨U,c,a,b⟩ ⟨V,d,e,h⟩
      refine ⟨U ∪ V,⟨c.1.union d.1,fun x => by simp only [Set.mem_union,c.2,d.2]⟩,
        Set.union_subset_union a e,?_⟩
      intro A Acl sub
      have m := b (A ∩ U) ⟨Acl.1.inter c.1,fun x => by
        simp only [Set.mem_inter_iff,Acl.2,c.2]⟩ Set.inter_subset_right
      have n := h (A \ U) ⟨Acl.1.diff c.1,fun x => by
        simp only [Set.mem_sdiff,Acl.2,c.2]⟩ (fun _ hx => (sub hx.1).resolve_left hx.2)
      have eq : A.indicator f = (A ∩ U).indicator f + (A \ U).indicator f := by
        have dis : Disjoint (A ∩ U) (A \ U) :=
          Set.disjoint_sdiff_right.mono_left Set.inter_subset_right
        have eq := Set.indicator_union_of_disjoint dis f
        rw [Set.inter_union_sdiff] at eq
        exact eq
      rw [eq]
      exact W.add_mem m n
    · intro x hx
      obtain ⟨g,hg,lg,cg,eg,nz⟩ := touch x hx
      let U := {t | f t = f x} ∩ {t | g t = g x}
      have cl : SymmOpen U :=
        ⟨(lc.isClopen_fiber _).inter (lg.isClopen_fiber _),fun t => by simp [U,even,eg]⟩
      refine ⟨U,mem_nhdsWithin_of_mem_nhds (cl.1.2.mem_nhds ⟨rfl,rfl⟩),U,cl,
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
      exact W.smul_mem _ (restrict_symm sep hg cg hV)
  obtain ⟨U,c,a,b⟩ := cover
  have eq : U.indicator f = f := by
    ext x
    by_cases h : x ∈ U
    · exact Set.indicator_of_mem h _
    · exact (Set.indicator_of_notMem h _).trans
        (by_contra fun ne => h (a (Ne.symm ne)))
  exact eq ▸ b U c Set.Subset.rfl

section Orbit
variable {Y G : Type*} [Group G] [AddCommGroup Y] [Module k Y]

def Cyclic (ω : G →* Y ≃ₗ[k] Y) (b : Y) : Prop :=
  Submodule.span k (Set.range (fun g => ω g b)) = ⊤

theorem orbit_stable (ω : G →* Y ≃ₗ[k] Y) (b : Y) (g : G) :
    ∀ y ∈ Submodule.span k (Set.range (fun h => ω h b)),
      ω g y ∈ Submodule.span k (Set.range (fun h => ω h b)) := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨h,rfl⟩ := hy
    exact Submodule.subset_span ⟨g*h,by simp⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul a z _ hz => rw [map_smul]; exact Submodule.smul_mem _ a hz

theorem cyclic_of_cover (ω : G →* Y ≃ₗ[k] Y) (b : Y) (val : Y →ₗ[k] X → k)
    (inj : Function.Injective val) (lc : ∀ y, IsLocallyConstant (val y))
    (cp : ∀ y, IsCompact (Function.support (val y))) (ev : ∀ y x, val y (-x) = val y x)
    (sep : Separates ((Submodule.span k (Set.range (fun g => ω g b))).map val))
    (cover : ∀ y x, val y x ≠ 0 → ∃ g, val (ω g b) x ≠ 0) : Cyclic ω b := by
  let S := Submodule.span k (Set.range (fun g => ω g b))
  apply top_unique
  intro y _
  have mem : val y ∈ S.map val := by
    apply patch sep (lc y) (cp y) (ev y)
    intro x hx
    obtain ⟨g,hg⟩ := cover y x hx
    exact ⟨val (ω g b),⟨_,Submodule.subset_span ⟨g,rfl⟩,rfl⟩,lc _,cp _,ev _,hg⟩
  obtain ⟨z,hz,eq⟩ := mem
  exact inj eq ▸ hz

variable {P : Type*} [Field P] [TopologicalSpace P]
    {ω : Bool → G →* Y ≃ₗ[k] Y} (D : Marks.Pair P ω)

/-- For the unary model, the given shear action separates points modulo sign. -/
theorem unary_cyclic (b : Y) (i : Bool) (nz : D.c i ≠ 0)
    (lc : ∀ y, IsLocallyConstant (D.val y)) (ev : ∀ y x, D.val y (-x) = D.val y x)
    (cover : ∀ x, ∃ g, D.val (ω i g b) x ≠ 0) : Cyclic (ω i) b := by
  apply cyclic_of_cover _ _ _ D.faithful lc D.compact ev _ (fun _ x _ => cover x)
  intro x y ne neg
  have diff : D.c i * x^2 ≠ D.c i * y^2 := by
    intro h
    have eq := mul_left_cancel₀ nz h
    simp only [pow_two] at eq
    exact (mul_self_eq_mul_self_iff.mp eq).elim ne neg
  obtain ⟨t,ht⟩ := D.nontrivial
  let a := t / (D.c i * x^2 - D.c i * y^2)
  refine ⟨_,⟨D.lc a i,?_⟩,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,orbit_stable (ω i) b (D.n a) z hz,funext (D.act i a z)⟩
  · intro e
    have eq : D.ψ (.ofAdd (a * (D.c i * x^2))) = D.ψ (.ofAdd (a * (D.c i * y^2))) :=
      Units.ext e
    have d : a * (D.c i * x^2) - a * (D.c i * y^2) = t := by
      rw [← mul_sub]
      exact div_mul_cancel₀ _ (sub_ne_zero.mpr diff)
    apply ht
    rw [← d, sub_eq_add_neg, ofAdd_add, ofAdd_neg, map_mul, map_inv, eq, mul_inv_cancel]

open Filter Topology

/-- Dilations alone take a nonzero value near zero to every nonzero point. -/
theorem ball_cyclic [NeBot (𝓝[≠] (0 : P))] (b : Y) (i : Bool) (nz : D.c i ≠ 0)
    (lc : ∀ y, IsLocallyConstant (D.val y)) (ev : ∀ y x, D.val y (-x) = D.val y x)
    (origin : D.val b 0 ≠ 0)
    (dilate : ∀ a : P, a ≠ 0 → ∃ g : G, ∃ c : k, c ≠ 0 ∧
      ∀ x, D.val (ω i g b) x = c * D.val b (a*x)) : Cyclic (ω i) b := by
  apply unary_cyclic D b i nz lc ev
  intro x
  by_cases hx : x = 0
  · exact ⟨1,by simpa [hx] using origin⟩
  have near : ∀ᶠ z in 𝓝[≠] (0 : P), D.val b z = D.val b 0 :=
    (lc b).eventually_eq 0 |>.filter_mono nhdsWithin_le_nhds
  have punct : ∀ᶠ z in 𝓝[≠] (0 : P), z ≠ 0 := self_mem_nhdsWithin
  obtain ⟨z,e,nz⟩ := (near.and punct).exists
  obtain ⟨g,c,hc,d⟩ := dilate (z / x) (div_ne_zero nz hx)
  exact ⟨g,by rw [d x,div_mul_cancel₀ _ hx,e]; exact mul_ne_zero hc origin⟩

end Orbit
end ACSP.Generation
