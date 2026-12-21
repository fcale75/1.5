import ACSP.SplitArtin

/-! # The uniform reciprocity relation from the product formula -/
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


namespace SplitArtin
variable {P : SplitPlaces E p} {bad : Set (HeightOneSpectrum (𝓞 E))} (A : SplitArtin k P bad N I split atR)

set_option maxHeartbeats 700000 in
include A in
theorem input (odd : p ≠ 2)
    (cover : ∀ q ∈ bad, q = P.v ∨ q = P.v' ∨ q = P.t ∨ q = P.t' ∨ q ∈ P.S) : Nonempty (ArtinInput k N I split atR p) := by
  classical
  obtain ⟨γ,u,w,diff,hu,hw,away⟩ := generator P.v P.two P.σ P.moved P.φ odd
  let D : PrimeGenerator p :=
    { E := E
      σ := P.σ
      γ := γ
      v := P.v.valuationOfNeZero
      distinct := diff
      emb := P.φ
      u := u
      w := w
      left := hu
      right := hw }
  have units (q : P.S) : ∃ z, includeUnits q.val z = embed q.val γ :=
    unit_value _ _ (away _ (fun eq => P.first (eq ▸ q.property)))
  choose z hz using units
  let T : P.S → Exceptional p := fun q => Exceptional.atPrime q.val
    (P.different _ q.property) (z q)
  refine ⟨{ J := ↥P.S
            D := D
            E := T
            law := ⟨A.g,A.outside,A.recV γ,A.recV (P.conjugate γ),A.recT w,?_⟩ }⟩
  intro ξ lc unram
  obtain ⟨χ,η,localC,ct,prod,good,v,v',atT,wild,t,t'⟩ := A.characters ξ lc unram
  let θ (q : P.S) := (χ q.val).comp (includeUnits q.val)
  refine ⟨η,θ,ct,fun q => (localC _).comp_continuous (continuous_include _),wild,atT w,?_⟩
  have outside (q : Pl) (a : q ≠ P.v) (b : q ≠ P.v') (c : q ≠ P.t)
      (d : q ≠ P.t') (e : q ∉ P.S) : χ q (embed q γ) = 1 := by
    obtain ⟨x,hx⟩ := unit_value _ _ (away q a)
    rw [← hx]
    apply good q _ x
    intro h
    rcases cover q h with h|h|h|h|h
    · exact a h
    · exact b h
    · exact c h
    · exact d h
    · exact e h
  have nd (ψ : E →+* ℚ_[p]) {q : Pl} (h : (2 : 𝓞 E) ∈ q.asIdeal) :
      q ≠ EmbeddingPrime.place ψ :=
    (EmbeddingPrime.away ψ (by simpa using h) odd).symm
  have main := four P.moved.symm (nd _ P.two) (nd _ P.two)
    (nd _ P.two') (nd _ P.two') P.different_places P.S P.first P.second
    (P.not_exceptional _) (P.not_exceptional _) (fun q => χ q (embed q γ)) outside (prod γ)
  have other (q : P.S) : θ q (z q) = χ q.val (embed q.val γ) :=
    congrArg (χ q.val) (hz q)
  change _ * _ * η u * _ * ∏ q : P.S, θ q (z q) = 1
  simp only [other]
  rw [v γ,v' γ,t γ u hu,t' γ w hw] at main
  exact main

end SplitArtin
end
end ACSP.TwoLines
