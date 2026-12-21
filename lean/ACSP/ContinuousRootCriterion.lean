import ACSP.ContinuousRootVanishing
import ACSP.TopModuleCycles

/-! # The list criterion is equivalent to vanishing in every degree, including zero -/
namespace ACSP.Wild
open TopRep CategoryTheory
noncomputable section
variable {W k : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  [Field k] [TopologicalSpace k] [DiscreteTopology k] (χ : W →* kˣ)

variable [LocallyCompactSpace W]
local notation "M" => rootModule χ
local notation "K" => homogeneousCochains (M)

theorem acyclic_iff_continuous :
    Acyclic χ ↔ ∀ n, Limits.IsZero (continuousCohomology n (M)) := by
  refine ⟨continuous_vanishing χ,?_⟩
  intro van n f sm eq len cl
  obtain ⟨a,rfl⟩ := curry_term χ (n+1) f len sm
  let x : (K).X n := ⟨a,(readTerm_invariant χ _ _).mpr eq⟩
  have z : ((K).d n (n+1)).hom x = 0 := by
    apply Subtype.ext
    rw [homogeneousCochains.d_apply]
    apply readTerm_injective
    change readTerm χ _ ((TopRep.d (M) (n+1)).hom a) = readTerm χ (n+2) 0
    rw [readTerm_d,cl,readTerm_zero]
  cases n with
  | zero =>
    obtain ⟨y,hy⟩ := boundaries_of_zero (K) 0 0 (by simp) (van 0) x z
    rw [HomologicalComplex.shape _ _ _ (by simp),TopModuleCat.hom_zero] at hy
    have az : a = 0 := congrArg Subtype.val hy.symm
    refine ⟨0,fun _ _ _ _ => IsLocallyConstant.const 0,?_,rfl,fun _ _ => rfl,?_⟩
    · intro g l
      exact (mul_zero _).symm
    · rw [az,readTerm_zero]
      exact funext (d_empty_support _ (fun _ => rfl))
  | succ n =>
    obtain ⟨y,hy⟩ := boundaries_of_zero (K) n (n+1) (by simp) (van (n+1)) x z
    refine ⟨readTerm χ (n+1) y.val,readTerm_smooth χ _ _,
      (readTerm_invariant χ _ _).mp y.property,rfl,readTerm_length χ _ _,?_⟩
    have he : (((K).d n (n+1)).hom y).val = a := congrArg Subtype.val hy
    rw [homogeneousCochains.d_apply] at he
    rw [← readTerm_d,he]

end
end ACSP.Wild

