import ACSP.CyclicOverQuadratic
import ACSP.CyclicUnitIndex

/-! # Local norm indices sufficient for the division case of B -/
namespace ACSP.Arithmetic.FiniteIsometries
open NumberField IsDedekindDomain HeightOneSpectrum Auxiliary Hermitian Hermitian.QuaternionModel
open TwoLines FiniteIdeles ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] {B : QuaternionModel F D} {C : FiniteIdeles.Reciprocity F}
    {r : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)


/-- Local norm indices for the extensions cut out by the cyclic quotients.
This includes the translation of the inertia and decomposition conditions
on K to unramified and split primes in the extension. -/
def LocalNormAtTwo (C : FiniteIdeles.Reciprocity F) (r : Pl)
    (two : (2 : 𝓞 F) ∈ r.asIdeal) : Prop :=
  ∀ (ε : TwoLines.Quadratic (Galois F)) (lc : IsLocallyConstant ε)
    (S : Set Pl), S.Finite → ∀ t ∈ S, below t ≠ 2 →
    (∀ g, ε (C.decomposition t g) = 1) → (∀ g, ε (C.decomposition r g) = 1) →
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
        (∀ q : HeightOneSpectrum (𝓞 E), q.under (𝓞 F) ∈ S →
          q = P.v ∨ q = P.v' ∨ q = P.t ∨ q = P.t' ∨ q ∈ P.S) →
        ∀ (K : Subgroup ε.ker) [K.Normal],
          CyclicAt ε (TwoLines.outside C.inertia S) (C.decomposition r) (below t) K →
          ∀ (L : IntermediateField E (AlgebraicClosure F)) [FiniteDimensional E L]
            [IsGalois E L] [IsCyclic (L ≃ₐ[E] L)],
            Module.finrank E L = K.index →
            (∀ a : AlgebraicClosure F ≃ₐ[E] AlgebraicClosure F,
              a ∈ L.fixingSubgroup ↔ TwoLines.Quadratic.overField lc a ∈ K) →
            let _ : NumberField L := NumberField.of_module_finite E L
            P.LocalNormIndices L

set_option maxHeartbeats 1000000 in
theorem CyclicFirstInequality.of_norms {two : (2 : 𝓞 F) ∈ r.asIdeal}
    (localNorm : LocalNormAtTwo C r two) :
    CyclicFirstInequality C r two := by
  intro ε lc S fin t ht odd split atR E inst prime deg P g hg act f hf pv h hh e ct inv pe cover K normal ram
  obtain ⟨L,fd,gal,cyc,eq,fix⟩ := TwoLines.Quadratic.cyclic_extension lc ram.opened ram.cyclic
  let _ : NumberField L := NumberField.of_module_finite E L
  have loc := localNorm ε lc S fin t ht odd split atR deg P g hg act f hf pv h hh e ct inv pe
    cover K ram L eq fix
  obtain ⟨n,hn⟩ := ram.degree
  have degree := eq.trans hn
  rw [hn]
  exact P.ray_from_units odd (TwoLines.Quadratic.involution hg act) n degree loc

end
end ACSP.Arithmetic.FiniteIsometries
