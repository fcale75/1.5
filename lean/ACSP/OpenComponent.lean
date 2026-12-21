import ACSP.ComponentLevel
import ACSP.DegreeOne
import ACSP.OverCompact

/-!
# Degree-one classes on an identity component

Start with a character over a prescribed compact subgroup R of the
adelic quotient. Enlarge R to an open level and restrict to a sufficiently
small member of the specified family. Its discrete arithmetic group has
an ordinary degree-one class with the required continuous character.
-/
namespace ACSP.Levels
open Kernel

variable {E A Γ k : Type} [Group E] [Group A] [Group Γ] [Field k]
    [TopologicalSpace E] [IsTopologicalGroup E] [TotallyDisconnectedSpace E]
    [TopologicalSpace A] [IsTopologicalGroup A] {p : E →* A} {R : Subgroup A}

structure ComponentLevels (R : Subgroup A) where
  good : Set (OpenSubgroup A)
  contains : ∀ U ∈ good, R ≤ U.toSubgroup
  base : ∃ U ∈ good, IsCompact (U : Set A)
  refine : ∀ U : OpenSubgroup A, R ≤ U.toSubgroup → ∃ W ∈ good, W ≤ U

omit [IsTopologicalGroup A] in
theorem ComponentLevels.realize (L : ComponentLevels R) (op : IsOpenMap p)
    (proper : IsProperMap p) (onto : Function.Surjective p) (f : V (R.comap p) k) :
    ∃ (U : OpenSubgroup A) (hu : U ∈ L.good) (F : V (pre p U) k),
      restrict (Subgroup.comap_mono (L.contains U hu)) F = f := by
  obtain ⟨U₀,h₀,cp⟩ := L.base
  let B : OpenSubgroup E := ⟨pre p U₀,U₀.isOpen.preimage proper.continuous⟩
  have inc : R.comap p ≤ B.toSubgroup := Subgroup.comap_mono (L.contains U₀ h₀)
  obtain ⟨W,hw,_,F,e⟩ := extend_compact_level B (proper.isCompact_preimage cp) inc f
  let U : OpenSubgroup A := ⟨W.toSubgroup.map p,op _ W.isOpen⟩
  have r : R ≤ U.toSubgroup := by
    intro a ha
    obtain ⟨g,hg⟩ := onto a
    exact ⟨g,hw (show p g ∈ R from hg.symm ▸ ha),hg⟩
  have back : pre p U ≤ W.toSubgroup := by
    intro x hx
    obtain ⟨y,hy,e⟩ := hx
    have m : x*y⁻¹ ∈ R.comap p := by
      change p (x*y⁻¹) ∈ R
      rw [map_mul,map_inv,e,mul_inv_cancel]
      exact R.one_mem
    simpa using W.mul_mem (hw m) hy
  obtain ⟨Z,hz,le⟩ := L.refine U r
  have sub : pre p Z ≤ W.toSubgroup := (Subgroup.comap_mono le).trans back
  exact ⟨Z,hz,restrict sub F,e⟩

noncomputable def onComponent (j : Γ →* E) (p : E →* A) (U : OpenSubgroup A) :
    V (pre p U) k →ₗ[k] HOne j p k (OrderDual.toDual U) :=
  (homs j p k (OrderDual.toDual U)).symm.toLinearMap.comp (discrete j _ k)

end ACSP.Levels
