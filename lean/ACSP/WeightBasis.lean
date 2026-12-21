import ACSP.WeightCoefficients
import ACSP.WeightGeneric

/-! # A basis of simultaneous weight vectors -/
namespace ACSP.Detection.WeightGroups
open Polynomial Filter Module
noncomputable section
variable {K V : Type} [NontriviallyNormedField K] [AddCommGroup V] [Module K V]

variable [FiniteDimensional K V]


variable (A : Kˣ →* V ≃ₗ[K] V)

def pure : Set V := {v | ∃ i : ℤ, ∀ u : Kˣ, A u v = (u:K)^i • v}

theorem pure_span (h : ∀ x, Expansion (fun u => A u x)) :
    Submodule.span K (pure A) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨s,e⟩ := h x
  obtain ⟨c,hc⟩ := e s (le_refl s)
  have eq : x = ∑ i ∈ s, c i := by simpa using hc 1
  rw [eq]
  exact Submodule.sum_mem _ (fun i hi => Submodule.subset_span ⟨i,eigenvectors A hc hi⟩)

theorem weights (h : ∀ x, Expansion (fun u => A u x)) :
    ∃ (b : Basis (Fin (finrank K V)) K V) (w : Fin (finrank K V) → ℤ),
      ∀ u : Kˣ, ∀ i, A u (b i) = (u:K)^w i • b i := by
  obtain ⟨s,sub,sp,li⟩ := exists_linearIndependent K (pure A)
  have span : ⊤ ≤ Submodule.span K (Set.range (Subtype.val : s → V)) := by
    have : Set.range (Subtype.val : s → V) = s := by ext; simp
    rw [this,sp,pure_span A h]
  let b := Basis.mk li span
  let e := b.indexEquiv (Module.finBasis K V)
  have all (i) : b.reindex e i ∈ pure A := by
    rw [Basis.reindex_apply]
    simp only [b,Basis.mk_apply]
    exact sub (e.symm i).property
  choose w hw using (show ∀ i, ∃ j : ℤ, ∀ u : Kˣ, A u (b.reindex e i) =
    (u:K)^j • b.reindex e i from all)
  exact ⟨b.reindex e,w,fun u i => hw i u⟩

end
end ACSP.Detection.WeightGroups
