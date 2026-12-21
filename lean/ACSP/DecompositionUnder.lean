import ACSP.RestrictLocalInertia
import ACSP.UnderCompletion
import ACSP.DivisionNormInputs

/-! # Comparing the local actions over a number field and an extension

The two embeddings of the global algebraic closure in a local algebraic
closure differ by one global automorphism, independent of the element
of the local Galois group.
-/
namespace ACSP.LocalIndex
open NumberField IsDedekindDomain HeightOneSpectrum Hermitian Arithmetic.FiniteIsometries
open LocalInertia FiniteIdeles TwoLines
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  LocalInertia.closureNorm LocalInertia.ultra
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (C : Reciprocity F) (q : HeightOneSpectrum (𝓞 E))
local notation "Ω" => AlgebraicClosure F
local notation "v" => q.under (𝓞 F)
local notation "K" => HeightOneSpectrum.adicCompletion F (q.under (𝓞 F))
local notation "M" => q.adicCompletion E
local notation "T" => AlgebraicClosure (q.adicCompletion E)
local notation "Γ" => Gal(AlgebraicClosure (q.adicCompletion E)/q.adicCompletion E)

theorem decomposition_under (j : Ω →+* T)
    (base : ∀ x : F, j (algebraMap F Ω x) =
      algebraMap M T (algebraMap E M (algebraMap F E x))) :
    ∃ a : Galois F, ∀ g : Γ, ∃ h : Galois K,
      (g ∈ inertia M → h ∈ inertia K) ∧
      ∀ x, j ((a * C.decomposition (v) h * a⁻¹) x) = g (j x) := by
  obtain ⟨f,ct,hf⟩ := PrimeTopology.extend_under («K» := F) q
  obtain ⟨i,hi⟩ := Progression.extend (L := AlgebraicClosure K) ((algebraMap M T).comp f)
  obtain ⟨a,ha⟩ := Progression.conjugate j (i.comp (C.embed (v))) (by
    intro x
    rw [RingHom.comp_apply,C.base,hi,RingHom.comp_apply,hf,base])
  refine ⟨a,fun g => ?_⟩
  obtain ⟨h,hr,act⟩ := restrict_inertia f ct i hi g
  refine ⟨h,hr,fun x => ?_⟩
  change j (a (C.decomposition (v) h (a.symm x))) = _
  rw [ha,RingHom.comp_apply,C.decomposition_action,act]
  change g ((i.comp (C.embed (v))) (a.symm x)) = _
  rw [← ha,AlgEquiv.apply_symm_apply]

end
end ACSP.LocalIndex
