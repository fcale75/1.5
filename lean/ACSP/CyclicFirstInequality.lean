import ACSP.CyclicRayIndex

/-! # The division case above 2 from a cyclic index inequality

The remaining input concerns the order of a quotient, without any
identification of local or global characters by reciprocity.
-/
namespace ACSP.Arithmetic.FiniteIsometries
open NumberField IsDedekindDomain HeightOneSpectrum Auxiliary Hermitian Hermitian.QuaternionModel
open TwoLines FiniteIdeles ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] {B : QuaternionModel F D} {C : FiniteIdeles.Reciprocity F}
    {r : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)


/-- For a cyclic extension of p-power degree d of the quadratic field,
unramified away from S and split at the chosen pair over 2, the ray
quotient modulo d-th powers has at least d elements. The degree is
the index of K in the absolute Galois group of the quadratic field.
The usual first inequality implies this using `SplitPlaces.lower_of_norm`. -/
def CyclicFirstInequality (C : FiniteIdeles.Reciprocity F) (r : Pl)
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
          K.index ≤ (P.ray K.index).index

set_option maxHeartbeats 950000 in
theorem CyclicFirstInequality.bound {two : (2 : 𝓞 F) ∈ r.asIdeal}
    (H : CyclicFirstInequality C r two) (hd : B.definite) (τ : F →+* ℝ) :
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
  have swap : Function.Involutive P.σ := by
    rw [ps]
    exact TwoLines.Quadratic.involution hg act
  obtain ⟨d,bound⟩ := P.ray_index odd swap
  apply wild_bound_of_cyclic lc odd (d := d)
  intro K normal ram
  have le := H ε lc S fin t ht odd split atR
    (TwoLines.Quadratic.degree lc hg) P g hg (by rw [ps]; exact act)
    f hf pv h hh e ct inv pe cover K ram
  obtain ⟨n,hn⟩ := ram.degree
  exact le.trans (by rw [hn]; exact bound n)

end
end ACSP.Arithmetic.FiniteIsometries
