import ACSP.ReciprocityFactors
import ACSP.ParityDivision

/-! # The character form of reciprocity at two split primes -/
namespace ACSP.TwoLines
open NumberField IsDedekindDomain HeightOneSpectrum Auxiliary Arithmetic
noncomputable section
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]
local notation "Pl" => HeightOneSpectrum (𝓞 E)
local notation "ι" => algebraMap (𝓞 E) E
open PrimeGenerator
variable {k : Type} [Field k]
open LocalProduct
variable {G W Y : Type} [Group G] [Group W] [Group Y] [TopologicalSpace G]
    {ε : Quadratic G} {j : W →* G} {r : Y →* G} {N : Subgroup G} {I : Subgroup W}
    {split : ∀ g, ε (j g) = 1} {atR : ∀ g, ε (r g) = 1}


/-- Places of the quadratic field above the fixed prime over two and
the auxiliary prime p. The finite exceptional set avoids both pairs. -/
structure SplitPlaces (E : Type) [Field E] [NumberField E] (p : ℕ) [Fact p.Prime] where
  σ : E ≃+* E
  v : HeightOneSpectrum (𝓞 E)
  two : (2 : 𝓞 E) ∈ v.asIdeal
  moved : conjugatePrime σ v ≠ v
  φ : E →+* ℚ_[p]
  S : Finset (HeightOneSpectrum (𝓞 E))
  first : v ∉ S
  second : conjugatePrime σ v ∉ S
  different : ∀ q ∈ S, (p : 𝓞 E) ∉ q.asIdeal

namespace SplitPlaces
variable (P : SplitPlaces E p)

abbrev v' := conjugatePrime P.σ P.v
abbrev t := EmbeddingPrime.place P.φ
abbrev t' := EmbeddingPrime.place (P.φ.comp P.σ.toRingHom)
abbrev conjugate : Eˣ →* Eˣ := Units.map P.σ.toMonoidHom

theorem two' : (2 : 𝓞 E) ∈ P.v'.asIdeal := by
  change RingOfIntegers.mapRingEquiv P.σ 2 ∈ P.v.asIdeal
  rw [map_ofNat]
  exact P.two

theorem different_places : P.t ≠ P.t' := by
  apply EmbeddingPrime.distinct
  intro eq
  apply P.moved
  have h : P.σ = RingEquiv.refl E := by
    ext x
    exact P.φ.injective (DFunLike.congr_fun eq x).symm
  unfold conjugatePrime
  rw [h]
  exact HeightOneSpectrum.ext rfl

theorem not_exceptional (ψ : E →+* ℚ_[p]) : EmbeddingPrime.place ψ ∉ P.S :=
  fun h => P.different _ h (EmbeddingPrime.over ψ)

end SplitPlaces

/-- A finite-order Galois character of the quadratic field gives local
characters satisfying the product formula for every principal element.
The two pairs of split places use conjugate reciprocity maps. -/
structure SplitArtin (k : Type) [Field k] (P : SplitPlaces E p) (bad : Set (HeightOneSpectrum (𝓞 E)))
    (N : Subgroup G) (I : Subgroup W)
    (split : ∀ g, ε (j g) = 1) (atR : ∀ g, ε (r g) = 1) where
  g : G
  outside : ε g ≠ 1
  recV : Eˣ → Y
  recT : ℤ_[p]ˣ → W
  characters : ∀ ξ : ε.ker →* kˣ, IsLocallyConstant ξ →
    (∀ a : G, ∀ x : ε.ker, x.val ∈ N → ξ (MulAut.conjNormal a x) = 1) →
    ∃ (χ : ∀ q : Pl, (q.adicCompletion E)ˣ →* kˣ) (η : ℤ_[p]ˣ →* kˣ),
      (∀ q, IsLocallyConstant (χ q)) ∧ IsLocallyConstant η ∧
      (∀ a : Eˣ, ∏ᶠ q, χ q (embed q a) = 1) ∧
      (∀ q, q ∉ bad →
        ∀ u, χ q (includeUnits q u) = 1) ∧
      (∀ a, χ P.v (embed P.v a) = ξ (above ε r atR (recV a))) ∧
      (∀ a, χ P.v' (embed P.v' a) =
        ξ (MulAut.conjNormal g (above ε r atR (recV (P.conjugate a))))) ∧
      (∀ u, η u = ξ (above ε j split (recT u))) ∧
      (∀ w ∈ I, ∃ u, η u = ξ (above ε j split w)) ∧
      (∀ a (u : ℤ_[p]ˣ), (u.val : ℚ_[p]) = P.φ a.val → χ P.t (embed P.t a) = η u) ∧
      (∀ a (u : ℤ_[p]ˣ), (u.val : ℚ_[p]) = P.φ (P.σ a.val) → χ P.t' (embed P.t' a) =
        ξ (MulAut.conjNormal g (above ε j split (recT u))))

end
end ACSP.TwoLines
