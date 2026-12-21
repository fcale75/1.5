import ACSP.ExceptionalPrimes
import ACSP.QuadraticIntegralNorm
import ACSP.QuadraticDegree

/-! # The class field theory input over the actual quadratic extension -/
namespace ACSP.Arithmetic.FiniteIsometries
open NumberField IsDedekindDomain HeightOneSpectrum Auxiliary Hermitian Hermitian.QuaternionModel
open TwoLines FiniteIdeles ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] {B : QuaternionModel F D} {C : FiniteIdeles.Reciprocity F}
    {r : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)


/-- Use the local characters of the quadratic field cut out by ε.
The two embeddings come from the specified decomposition maps. The
character identity is the product formula for every principal element. -/
def QuadraticReciprocity (C : FiniteIdeles.Reciprocity F) (r : Pl)
    (two : (2 : 𝓞 F) ∈ r.asIdeal) : Prop :=
  ∀ (ε : TwoLines.Quadratic (Galois F)) (lc : IsLocallyConstant ε)
    (S : Set Pl), S.Finite → ∀ t ∈ S, below t ≠ 2 →
    ∀ (split : ∀ g, ε (C.decomposition t g) = 1) (atR : ∀ g, ε (C.decomposition r g) = 1),
      let E := IntermediateField.fixedField ε.ker
      let _ : NumberField E := TwoLines.Quadratic.field lc
      let _ : Fact (below t).Prime := ⟨below_prime t⟩
      Module.finrank F E = 2 →
      ∀ (P : SplitPlaces E (below t)) (g : Galois F), ε g ≠ 1 → (∀ x, (P.σ x).val = g x.val) →
      ∀ (f : (E) →+* r.adicCompletion F),
        (∀ x, algebraMap (r.adicCompletion F) (AlgebraicClosure (r.adicCompletion F)) (f x) =
          C.embed r x.val) →
        P.v = SplitEmbedding.place f two →
      ∀ (h : (E) →+* t.adicCompletion F),
        (∀ x, algebraMap (t.adicCompletion F) (AlgebraicClosure (t.adicCompletion F)) (h x) =
          C.embed t x.val) →
      ∀ (e : t.adicCompletion F ≃+* ℚ_[below t]), Continuous e → Continuous e.symm →
        P.φ = e.toRingHom.comp h →
        Nonempty (SplitArtin (AlgebraicClosure (ZMod 2)) P {q | q.under (𝓞 F) ∈ S}
          (TwoLines.outside C.inertia S) (localWild C t) split atR)

theorem negative_radicand (hd : B.definite) (τ : F →+* ℝ) (f : ℕ) (β : Dˣ) :
    τ (radicand B f β).val < 0 := by
  change τ (-(2:F)^f * (B.normUnits β).val) < 0
  rw [map_mul,map_neg,map_pow,map_ofNat]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (B.positive_norm hd β τ)

set_option maxHeartbeats 950000 in
theorem QuadraticReciprocity.artin {two : (2 : 𝓞 F) ∈ r.asIdeal}
    (H : QuadraticReciprocity C r two) (hd : B.definite) (τ : F →+* ℝ) :
    artinAt B C r := by
  intro β ε root lc S fin t ht odd deg single split atR
  let E := IntermediateField.fixedField ε.ker
  let _ : NumberField E := TwoLines.Quadratic.field lc
  obtain ⟨g,hg⟩ := TwoLines.Quadratic.nontrivial root τ (negative_radicand hd τ _ β)
  obtain ⟨σ,act,fix,ne⟩ := TwoLines.Quadratic.swap lc hg
  obtain ⟨f,hf,base⟩ := TwoLines.Quadratic.split (C := C.toFrobeniusPlaces) atR
  obtain ⟨h,hh,base'⟩ := TwoLines.Quadratic.split (C := C.toFrobeniusPlaces) split
  obtain ⟨pt,e,ct,inv⟩ := deg
  let φ := e.toRingHom.comp h
  have loc := SplitPlaces.under_embedding φ e ct (fun a => congrArg e (base' a))
  obtain ⟨P,ps,pv,pe,cover⟩ := SplitPlaces.build fin single σ
    (TwoLines.Quadratic.norm_integer hg act)
    (SplitEmbedding.place f two) (SplitEmbedding.over f two)
    (SplitEmbedding.moved f two σ base fix ne) φ loc
  obtain ⟨law⟩ := H ε lc S fin t ht odd split atR
    (TwoLines.Quadratic.degree lc hg) P g hg (by rw [ps]; exact act)
    f hf pv h hh e ct inv pe
  exact (law.input odd cover).some.bound odd

end
end ACSP.Arithmetic.FiniteIsometries
