import ACSP.IsometryFactors
import ACSP.BlockPlace

/-! # Extension by the identity is a closed embedding in the local groups -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Sp Topology NumberField IsDedekindDomain Filter Module
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation

variable {F D I J : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] {B : QuaternionModel F D} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {a : I → Fˣ} {d : I ⊕ J → Fˣ}
    {M N : LocalGroups (HeightOneSpectrum (𝓞 F))} {t : ℕ} [Fact t.Prime]
local notation "Pl" => HeightOneSpectrum (𝓞 F)

namespace IsometryFactors
variable (S : IsometryFactors B (d ∘ Sum.inl) M) (T : IsometryFactors B d N)
    (v : HeightOneSpectrum (𝓞 F))
local notation "ι" => algebraMap F (v.adicCompletion F)
local notation "Dᵥ" => B.completed v
local notation "C" => B.localModel (algebraMap F (v.adicCompletion F))
local notation "aᵥ" => localDiagonal d (algebraMap F (v.adicCompletion F))

def block : M.G v →* N.G v :=
  (T.model v).symm.toMonoidHom.comp
    (((C).block aᵥ).comp (S.model v).toMonoidHom)

omit [DecidableEq I] [DecidableEq J] in
theorem block_apply (g : M.G v) :
    T.model v (S.block T v g) = (C).block aᵥ (S.model v g) :=
  (T.model v).apply_symm_apply _

theorem rational_block (g : (B.hermitian (d ∘ Sum.inl)).group) :
    S.block T v (S.loc v g) = T.loc v (B.block d g) := by
  apply (T.model v).injective
  rw [S.block_apply,S.loc_apply,T.loc_apply,B.local_block]

omit [DecidableEq I] [DecidableEq J] in
theorem block_continuous : Continuous (S.block T v) := by
  apply (T.topology v).continuous_iff.mpr
  apply continuous_pi
  intro x
  apply continuous_pi
  rintro (i|j) <;> simp only [Function.comp_def,S.block_apply]
  · exact (continuous_apply_apply (x ∘ Sum.inl) i).comp (S.topology v).continuous
  exact continuous_const

omit [DecidableEq I] [DecidableEq J] in
theorem block_injective : Function.Injective (S.block T v) :=
  (T.model v).symm.injective.comp (((C).block_injective aᵥ).comp (S.model v).injective)

omit [DecidableEq I] [DecidableEq J] in
theorem block_embedding : IsEmbedding (S.block T v) := by
  let read := fun g : N.G v => fun x : I → Dᵥ => (T.model v g).val (pad J x) ∘ Sum.inl
  have ct : Continuous read := continuous_pi fun x => continuous_pi fun i =>
    (continuous_apply_apply (pad J x) (Sum.inl i)).comp (T.topology v).continuous
  apply IsEmbedding.of_comp (S.block_continuous T v) ct
  have h : read ∘ S.block T v =
      fun g => ((S.model v g).val : (I → Dᵥ) → I → Dᵥ) := by
    funext g x
    simp only [read,Function.comp_apply,S.block_apply]
    rfl
  rw [h]
  exact ⟨S.topology v,fun _ _ eq => (S.model v).injective
    (Subtype.ext (LinearEquiv.ext fun x => congrFun eq x))⟩

theorem block_closed : IsClosedEmbedding (S.block T v) := by
  refine ⟨S.block_embedding T v,?_⟩
  have eq : Set.range (S.block T v) = ⋂ (x : I ⊕ J → Dᵥ) (_ : x ∘ Sum.inl = 0),
      {g | (T.model v g).val x = x} := by
    ext g
    simp only [Set.mem_iInter,Set.mem_ofPred_eq,Set.mem_range]
    constructor
    · rintro ⟨z,rfl⟩ x hx
      rw [S.block_apply]
      funext i
      cases i with
      | inr _ => rfl
      | inl i =>
        change (S.model v z).val (x ∘ Sum.inl) i = (x ∘ Sum.inl) i
        rw [hx,map_zero]
    intro h
    have fix : FixesComplement (B := C) (d := aᵥ) (T.model v g) := h
    obtain ⟨z,hz⟩ := fix.mem
    refine ⟨(S.model v).symm z,(T.model v).injective ?_⟩
    rw [S.block_apply]
    exact (congrArg ((C).block aᵥ) ((S.model v).apply_symm_apply z)).trans hz
  rw [eq]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply x).comp (T.topology v).continuous) continuous_const

end IsometryFactors
end
end ACSP.Arithmetic
