import ACSP.NormFromAction

/-! # Local norm indices over an intermediate number field -/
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

set_option maxHeartbeats 800000 in
theorem norms_over (usual : AtOdd.usualInertia C)
    {r : Pl} {S : Set Pl}
    (kill : ∀ (b : Gal(Ω/E)) (a h : Galois F), b.restrictScalars F = a * h * a⁻¹ →
      (h ∈ (C.decomposition r).range ∨ h ∈ outside C.inertia S) → b ∈ L.fixingSubgroup)
    (q : Pr) :
    ∃ N : Subgroup (q.adicCompletion E)ˣ, IsOpen (N : Set (q.adicCompletion E)ˣ) ∧
      N.index = placeDegree L q ∧
      (q.under (𝓞 F) = r → placeDegree L q = 1) ∧
      (q.under (𝓞 F) = r ∨ q.under (𝓞 F) ∉ S → localUnits q ≤ N) ∧
      ∀ a : Lˣ, component q ((data E).δ (Units.map (Algebra.norm E) a)) ∈ N := by
  let M := q.adicCompletion E
  let T := AlgebraicClosure M
  obtain ⟨j,hj⟩ := Progression.extend (L := Ω) ((algebraMap M T).comp (algebraMap E M))
  have base (x : F) : j (algebraMap F Ω x) =
      algebraMap M T (algebraMap E M (algebraMap F E x)) := hj (algebraMap F E x)
  obtain ⟨a,ha⟩ := decomposition_under C q j base
  obtain ⟨ρ,act⟩ := action_above q j hj
  obtain ⟨N,op,idx,sp,un,compat⟩ := norms_above q L j hj ρ act
  have fix (g : Gal(T/M)) (hg : q.under (𝓞 F) = r ∨
      q.under (𝓞 F) ∉ S ∧ g ∈ inertia M) : ρ g ∈ L.fixingSubgroup := by
    obtain ⟨h,hi,eq⟩ := ha g
    apply kill (ρ g) a (C.decomposition (q.under (𝓞 F)) h)
    · exact AlgEquiv.ext fun x => j.injective ((act g x).trans (eq x).symm)
    rcases hg with hr|⟨away,hg⟩
    · left
      rw [← hr]
      exact ⟨h,rfl⟩
    right
    apply (le_iSup₂ (f := fun w (_ : w ∉ S) => C.inertia w) _ away)
    rw [usual]
    exact ⟨h,hi hg,rfl⟩
  exact ⟨N,op,idx,fun hr => sp (fun g => fix g (.inl hr)),
    fun ok => un fun g hg => fix g (ok.imp_right (fun h => ⟨h,hg⟩)),compat⟩

end
end ACSP.LocalIndex
