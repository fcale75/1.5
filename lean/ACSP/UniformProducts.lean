import ACSP.PrescribedProduct

/-!
# A common set of inert places for all choices of depth

The set omitted because of the support of the operators is independent
of the depths. The relation on the local span is also independent of
the choice of dual bases.
-/
namespace ACSP.Balls
open Filter Sp.Line
noncomputable section
variable {T k K J I : Type} [Field k] [Group T] [Group K]
    [TopologicalSpace T] {Δ : Subgroup T} {θ : T ≃* T}
    {W Z : Submodule k (T → k)} {j : K →* T}
    {R : Subgroup T} {v : J → OddPlace T k Δ}
    {P : I → Type} [∀ q, NontriviallyNormedField (P q)] [∀ q, CharZero (P q)]
    [∀ q, ProperSpace (P q)] [∀ q, TotallyDisconnectedSpace (P q)]
    {C : Counting I} {D : ∀ q, Local k T (P q)} {f : ℕ} {S : Set I}

theorem uniform_products (many : C.Positive (Pairs D θ f W Z ∩ S))
    (apart : ∀ᶠ q in cofinite, ∀ s ∈ R, ∀ g, Commute ((D q).i g) s)
    (make : ∀ m : J → ℕ, ∃ z, Prescribed j Δ R v m W Z z) :
    ∃ z : (J → ℕ) → T → k, (∀ m, Prescribed j Δ R v m W Z (z m)) ∧
      C.Positive {q | q ∈ S ∧ ∀ m, EvenSpectrum (D q).i (D q).ψ (D q).d.O (z m)} := by
  choose z hz using make
  have hit : ∃ᶠ q in C.full, q ∈ Pairs D θ f W Z ∩ S := C.frequently.mpr many
  refine ⟨z,hz,C.frequently.mp ((hit.and_eventually
    (apart.filter_mono C.le_cofinite)).mono ?_)⟩
  rintro q ⟨⟨⟨E,_,pair⟩,hs⟩,comm⟩
  exact ⟨hs,fun m => (hz m).even pair comm⟩

end
end ACSP.Balls
