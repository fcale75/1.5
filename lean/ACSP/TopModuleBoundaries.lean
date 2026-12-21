import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic

/-! # Vanishing for a complex of topological vector spaces over a discrete field -/
namespace ACSP.Wild
open CategoryTheory
variable {k : Type} [Field k] [TopologicalSpace k] [DiscreteTopology k]

theorem injective_mono {X Y : TopModuleCat.{0} k} (f : X ⟶ Y) [Mono f] :
    Function.Injective f.hom := by
  intro x y h
  let a (z : X) : TopModuleCat.of k k ⟶ X :=
    TopModuleCat.ofHom ⟨LinearMap.toSpanSingleton k X z,continuous_of_discreteTopology⟩
  have e : a x = a y := by
    apply (cancel_mono f).mp
    apply ConcreteCategory.hom_ext
    intro t
    change f.hom (t • x) = f.hom (t • y)
    rw [map_smul,map_smul,h]
  have he := ConcreteCategory.congr_hom e (1 : k)
  change (1 : k) • x = (1 : k) • y at he
  simpa using he

theorem zero_of_boundaries (K : CochainComplex (TopModuleCat.{0} k) ℕ) (n : ℕ)
    (h : ∀ x : K.X n, (K.d n (n+1)).hom x = 0 →
      ∃ i, ∃ y : K.X i, (K.d i n).hom y = x) :
    Limits.IsZero (K.homology n) := by
  rw [Limits.IsZero.iff_id_eq_zero,← cancel_epi (K.homologyπ n),Category.comp_id,Limits.comp_zero]
  ext x
  have z : (K.d n (n+1)).hom ((K.iCycles n).hom x) = 0 :=
    ConcreteCategory.congr_hom (K.iCycles_d n (n+1)) x
  obtain ⟨i,y,hy⟩ := h _ z
  have e : (K.toCycles i n).hom y = x :=
    injective_mono (K.iCycles n) ((ConcreteCategory.congr_hom (K.toCycles_i i n) y).trans hy)
  rw [← e]
  exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ i n) y

end ACSP.Wild
