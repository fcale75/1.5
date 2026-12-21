import ACSP.NormAboveQuadratic

/-! # The local norm condition for a prescribed split pair -/
namespace ACSP.LocalIndex
open NumberField IsDedekindDomain HeightOneSpectrum Hermitian Arithmetic.FiniteIsometries
open LocalInertia FiniteIdeles TwoLines SquareClasses
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  LocalInertia.closureNorm LocalInertia.ultra
variable {F : Type} [Field F] [NumberField F] (C : Reciprocity F)
local notation "Ω" => AlgebraicClosure F
variable {E : IntermediateField F (AlgebraicClosure F)} [NumberField E]
    (L : IntermediateField E (AlgebraicClosure F)) [NumberField L] [IsGalois E L]
    [IsCyclic (L ≃ₐ[E] L)]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Pr" => HeightOneSpectrum (𝓞 E)
variable {p : ℕ} [Fact p.Prime] (P : SplitPlaces E p) {r : HeightOneSpectrum (𝓞 F)}

theorem under_chosen (two : (2 : 𝓞 F) ∈ r.asIdeal)
    (f : E →+* r.adicCompletion F)
    (hf : ∀ x, algebraMap (r.adicCompletion F) (AlgebraicClosure (r.adicCompletion F)) (f x) =
      C.embed r x.val) :
    (SplitEmbedding.place f two).under (𝓞 F) = r := by
  have base (x : F) : f (algebraMap F E x) = algebraMap F (r.adicCompletion F) x :=
    (algebraMap (r.adicCompletion F) (AlgebraicClosure (r.adicCompletion F))).injective
      ((hf _).trans (C.base r x))
  apply asIdeal_injective
  ext x
  change algebraMap (𝓞 F) (𝓞 E) x ∈ SplitEmbedding.ideal f ↔ _
  rw [SplitEmbedding.mem,← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply (𝓞 F) F E,
    base]
  exact FinitePlace.norm_lt_one_iff_mem F r x

theorem pair_indices (usual : AtOdd.usualInertia C) {S : Set Pl}
    (kill : ∀ (b : Gal(Ω/E)) (a h : Galois F), b.restrictScalars F = a * h * a⁻¹ →
      (h ∈ (C.decomposition r).range ∨ h ∈ outside C.inertia S) → b ∈ L.fixingSubgroup)
    (first : P.v.under (𝓞 F) = r) (fix : ∀ x, P.σ (algebraMap F E x) = algebraMap F E x)
    (cover : ∀ q : Pr, q.under (𝓞 F) ∈ S →
      q = P.v ∨ q = P.v' ∨ q = P.t ∨ q = P.t' ∨ q ∈ P.S) :
    P.LocalNormIndices L := by
  intro q
  obtain ⟨N,op,idx,sp,un,compat⟩ := norms_over C L usual kill q
  have over (h : q = P.v ∨ q = P.v') : q.under (𝓞 F) = r := by
    rcases h with rfl|rfl
    · exact first
    exact (under_conjugate P.σ fix P.v).trans first
  refine ⟨N,op,idx,fun h => sp (over h),?_,compat⟩
  intro nt nt' away
  apply un
  by_cases hs : q.under (𝓞 F) ∈ S
  · left
    apply over
    rcases cover q hs with h|h|h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · exact (nt h).elim
    · exact (nt' h).elim
    · exact (away h).elim
  exact Or.inr hs

end
end ACSP.LocalIndex
