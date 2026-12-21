import ACSP.AdelicClosure

/-!
# Comparing two closures by coordinates on the rational subgroup

The ambient coordinate spaces need no group structure. Continuous
formulas in both directions on rational points give the required
closed inclusion of the first group into the second.
-/
namespace ACSP.Arithmetic
open Topology
noncomputable section
variable {R G H X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace G] [TopologicalSpace H] [T2Space H]

theorem closed_of_recovery {f : G → H} {g : H → X} (cf : Continuous f) (cg : Continuous g)
    (cl : IsClosedEmbedding (g ∘ f)) : IsClosedEmbedding f := by
  have graph : IsClosedEmbedding (fun x => (x,f x)) := by
    refine ⟨isEmbedding_graph cf,?_⟩
    have e : Set.range (fun x => (x,f x)) = {y | f y.1 = y.2} := by
      ext y
      exact ⟨by rintro ⟨x,rfl⟩; rfl,fun h => ⟨y.1,Prod.ext rfl h⟩⟩
    rw [e]
    exact isClosed_eq (cf.comp continuous_fst) continuous_snd
  apply IsClosedEmbedding.of_comp (isEmbedding_graph cg)
  exact (IsClosedEmbedding.id.prodMap cl).comp
    ((Homeomorph.prodComm G H).isClosedEmbedding.comp graph)

variable [Group G] [Group R] [Group H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [T2Space X]

theorem compare_closures (d : R →* G) (e : R →* H) (dense : DenseRange d)
    {i : G → X} {j : H → Y} (ci : IsClosedEmbedding i) (cj : IsClosedEmbedding j)
    {read : G → Y} {recover : H → X} (cr : Continuous read) (cs : Continuous recover)
    (fwd : ∀ r, read (d r) = j (e r)) (back : ∀ r, recover (e r) = i (d r)) :
    ∃ m : G →* H, IsClosedEmbedding m ∧ ∀ r, m (d r) = e r := by
  have hit (x : G) : ∃ y, j y = read x := by
    exact dense.induction_on (p := fun a => read a ∈ Set.range j) x
      (cj.isClosed_range.preimage cr) fun r => ⟨_,(fwd r).symm⟩
  choose m hm using hit
  have cm : Continuous m := cj.isInducing.continuous_iff.mpr (cr.congr fun x => (hm x).symm)
  have rat (r : R) : m (d r) = e r := cj.injective ((hm _).trans (fwd r))
  have mul (x y : G) : m (x * y) = m x * m y := by
    refine dense.induction_on₂ (p := fun a b => m (a*b) = m a * m b)
      (isClosed_eq (cm.comp (continuous_fst.mul continuous_snd))
        ((cm.comp continuous_fst).mul (cm.comp continuous_snd))) ?_ x y
    intro a b
    rw [← map_mul,rat,rat,rat,map_mul]
  have cl : IsClosedEmbedding m := by
    apply closed_of_recovery cm cs
    rw [dense.equalizer (cs.comp cm) ci.continuous (funext fun r => by
      change recover (m (d r)) = _
      rw [rat,back]
      rfl)]
    exact ci
  exact ⟨⟨⟨m,by simpa using rat 1⟩,mul⟩,cl,rat⟩

end
end ACSP.Arithmetic
