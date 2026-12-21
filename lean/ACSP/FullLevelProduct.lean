import ACSP.ProductValue

/-!
# Pairing after prescribing two families of local characters

The two maps may involve arbitrary finite linear combinations of
translations. The spare place commutes with the compact group at r
and with the places where characters have been prescribed.
-/
namespace ACSP.Balls
open ClassSet Module
noncomputable section
variable {T K G k : Type} [Group T] [Group K] [Group G] [Field k]
    [TopologicalSpace T] [IsTopologicalGroup T]
    {j : K →* T} {i : G →* T} {W Z : Submodule k (T → k)} {Δ : Subgroup T}

theorem Paired.full_level (H : Paired j W Z)
    (strong : Dense {t : T | ∃ δ ∈ Δ, ∃ g, t = δ * i g})
    (comm : ∀ t g, Commute (j t) (i g))
    {A : W →ₗ[k] T → k} {B : Z →ₗ[k] T → k}
    (ha : ∀ y, A y ∈ functions k Δ) (hb : ∀ y, B y ∈ functions k Δ)
    (eqA : ∀ g y, A (H.first.act g y) = right k (j g) (A y))
    (eqB : ∀ g y, B (H.second.act g y) = right k (j g) (B y))
    (na : A ≠ 0) (nb : B ≠ 0)
    (S : Set T) (away : ∀ s ∈ S, ∀ g, Commute s (i g))
    (χ ψ : T → k)
    (first : ∀ s ∈ S, ∀ y x, A y (x*s) = χ s * A y x)
    (second : ∀ s ∈ S, ∀ y x, B y (x*s) = ψ s * B y x) :
    ∃ (d : Dual k W ≃ₗ[k] Z) (g h : G),
      let z := product d (moveBy A (i g)) (moveBy B (i h))
      z ∈ functions k Δ ∧ z 1 ≠ 0 ∧ (∀ u : K, ∀ x, z (x*j u) = z x) ∧
        ∀ s ∈ S, ∀ x, z (x*s) = χ s * ψ s * z x := by
  obtain ⟨d,hd⟩ := H.dual
  obtain ⟨g,h,nz⟩ := product_nonzero d strong ha hb na (H.second.injective eqB nb)
  have := H.first.finite
  refine ⟨d,g,h,product_automorphic _ _ _ (fun y => translate (ha y) (i g))
    (fun y => translate (hb y) (i h)),nz,?_,?_⟩
  · exact product_fixed _ _ _ H hd (moveBy_commute eqA (fun t => comm t g))
      (moveBy_commute eqB (fun t => comm t h))
  · intro s hs x
    apply product_character
    · intro y
      change A y (x*s*i g) = χ s * A y (x*i g)
      rw [mul_assoc,(away s hs g).eq,← mul_assoc,first s hs]
    · intro y
      change B y (x*s*i h) = ψ s * B y (x*i h)
      rw [mul_assoc,(away s hs h).eq,← mul_assoc,second s hs]

end
end ACSP.Balls
