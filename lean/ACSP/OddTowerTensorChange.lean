import ACSP.OddTowerRepresentationChange

/-! Identify the two adelic actions using the change of completion. -/
namespace ACSP.Arithmetic
open Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
variable {R S G k : Type} [Group R] [Group S] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G] [Field k]

theorem tensor_in_coordinates (ρ : R →* G) (α : S ≃* R)
    {J Y L : Type} [Group L] [AddCommGroup Y] [Module k Y]
    (i : L →* G) (ω : J → L →* Y ≃ₗ[k] Y)
    (dense : DenseRange ρ)
    (emb : ∀ U : OpenSubgroup G, IsCompact (U : Set G) →
      ∃ onto : Function.Surjective (p ρ U),
        Weil.tensorEmbedding (V := X (GroupOf ρ U) (p ρ U).ker k) ((Kernel.adelic k onto (ker_inner (p ρ U))).comp i) ω) :
    ∀ U : OpenSubgroup G, IsCompact (U : Set G) →
      ∃ onto : Function.Surjective (p (ρ.comp α.toMonoidHom) U),
        Weil.tensorEmbedding (V := X (GroupOf (ρ.comp α.toMonoidHom) U) (p (ρ.comp α.toMonoidHom) U).ker k) ((Kernel.adelic k onto (ker_inner (p (ρ.comp α.toMonoidHom) U))).comp i) ω := by
  intro U cp
  obtain ⟨onto,old⟩ := emb U cp
  obtain ⟨e,he⟩ := change_completion ρ U cp α
  have onto' := (Arithmetic.properties (ρ.comp α.toMonoidHom) U cp (change_dense ρ α dense)).1
  exact ⟨onto',change_tensor (π := p ρ U) (δ := p (ρ.comp α.toMonoidHom) U)
    e he onto onto' i ω old⟩

end ACSP.Arithmetic
