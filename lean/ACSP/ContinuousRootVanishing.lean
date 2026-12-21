import ACSP.ContinuousRootDifferential
import ACSP.ContinuousRootCurrying
import ACSP.TopModuleBoundaries

/-! # From the averaged prism to vanishing of mathlib continuous cohomology -/
namespace ACSP.Wild
open TopRep CategoryTheory
noncomputable section
variable {W k : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  [Field k] [TopologicalSpace k] [DiscreteTopology k] (χ : W →* kˣ)

variable [LocallyCompactSpace W]
local notation "M" => rootModule χ
local notation "K" => homogeneousCochains (M)

theorem root_primitive (h : Acyclic χ) (n : ℕ) (x : (K).X n)
    (z : ((K).d n (n+1)).hom x = 0) :
    ∃ b : Term χ n, b ∈ (resolutionX (M) n).ρ.invariants ∧
      (n = 0 → b = 0) ∧ (TopRep.d (M) n).hom b = x.val := by
  have dz : (TopRep.d (M) (n+1)).hom x.val = 0 := by
    rw [← homogeneousCochains.d_apply,z]
    rfl
  have closed : d (readTerm χ (n+1) x.val) = 0 := by
    rw [← readTerm_d,dz,readTerm_zero]
  obtain ⟨a,sm,eq,empty,len,da⟩ := h n _ (readTerm_smooth χ _ _)
    ((readTerm_invariant χ _ _).mp x.property) (readTerm_length χ _ _) closed
  obtain ⟨b,hb⟩ := curry_term χ n a len sm
  refine ⟨b,(readTerm_invariant χ n b).mpr (hb.symm ▸ eq),?_,?_⟩
  · rintro rfl
    exact (congrFun hb []).trans empty
  · apply readTerm_injective
    rw [readTerm_d,hb,da]

theorem continuous_vanishing (h : Acyclic χ) (n : ℕ) :
    Limits.IsZero (continuousCohomology n (M)) := by
  apply zero_of_boundaries
  intro x z
  obtain ⟨b,inv,emp,e⟩ := root_primitive χ h n x z
  cases n with
  | zero =>
    refine ⟨0,0,?_⟩
    rw [emp rfl,map_zero] at e
    rw [map_zero]
    exact Subtype.ext e
  | succ n =>
    refine ⟨n,⟨b,inv⟩,Subtype.ext ?_⟩
    rw [homogeneousCochains.d_apply]
    exact e

end
end ACSP.Wild

