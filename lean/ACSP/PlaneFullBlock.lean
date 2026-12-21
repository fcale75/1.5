import ACSP.FullBlockInversion

/-! # The plane and the full group coincide in quaternionic dimension three -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain
open Auxiliary Kernel Sp
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
noncomputable section

theorem empty_complement {F D I J : Type} [Field F] [Ring D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [IsEmpty J]
    (B : QuaternionModel F D) (d : I ⊕ J → Fˣ) : Function.Surjective (B.block d) := by
  intro g
  suffices h : FixesComplement g from h.mem
  intro x hx
  have eq : x = 0 := by
    funext i
    cases i with
    | inl i => exact congrFun hx i
    | inr j => exact isEmptyElim j
  rw [eq,map_zero]

theorem IsometryFactors.full_block {F D I J : Type} [Field F] [NumberField F]
    [DivisionRing D] [StarRing D] [Algebra F D] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [IsEmpty J] {B : QuaternionModel F D}
    {d : I ⊕ J → Fˣ} {M N : LocalGroups (HeightOneSpectrum (𝓞 F))}
    (S : IsometryFactors B (d ∘ Sum.inl) M) (T : IsometryFactors B d N)
    (s : S.standard) (t : T.standard) {v : HeightOneSpectrum (𝓞 F)}
    (h : FiniteAbAway (T.diagonal t) v) : FiniteAbAway (S.diagonal s) v := by
  let α := MulEquiv.ofBijective (B.block d) ⟨B.block_injective d,empty_complement B d⟩
  refine h.pullback α (S.inclusion T s t) ?_ (fun x => (S.diagonal_block T s t x).symm)
  intro y
  obtain ⟨x,hx⟩ := empty_complement (B.localModel (algebraMap F (v.adicCompletion F)))
    (localDiagonal d (algebraMap F (v.adicCompletion F))) (T.model v y)
  refine ⟨(S.model v).symm x,(T.model v).injective ?_⟩
  change T.model v (S.block T v _) = _
  rw [S.block_apply]
  exact (congrArg ((B.localModel (algebraMap F (v.adicCompletion F))).block
    (localDiagonal d (algebraMap F (v.adicCompletion F)))) ((S.model v).apply_symm_apply x)).trans hx

theorem TrivialAbAway.finite {ι R : Type} [Group R] {N : LocalGroups ι}
    {δ : R →* N.H} {v : ι} (h : TrivialAbAway δ v) : FiniteAbAway δ v := by
  obtain ⟨W,cw,sub⟩ := h
  exact ⟨W,cw,inferInstance⟩

end
end ACSP.Arithmetic
