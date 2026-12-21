import ACSP.NormAttachment
import ACSP.NormSeparation
import ACSP.EmbeddingPrime

/-!
# The remaining automorphic input at a definite quaternion algebra

The two-dimensional attachment is needed only for eigenforms in the
orthogonal complement of the norm characters. For the characters
themselves we use abelian reciprocity.
-/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)}
    {H Z : Type} [Group H] [TopologicalSpace H] [CommGroup Z] [TopologicalSpace Z]
    {r : L.Place H} {ν : H →* Z} {S : Set H} {R : Reciprocity F}
    {cp : IsCompact (U : Set L.H)} {recip : R.wild r.v →* Z}
local notation "K₂" => PadicAlgCl 2


variable {t : ℕ} [Fact t.Prime] {s : Split N ℚ_[t]}

theorem odd_embedding (σ : F →+* ℚ_[t]) (large : 3 < t) :
    AwayFromTwo (Auxiliary.EmbeddingPrime.place σ) := by
  rw [awayFromTwo_iff]
  intro h
  have d : t ∣ 2 := (Auxiliary.EmbeddingPrime.nat_mem σ 2).mp (by rw [Nat.cast_ofNat]; exact h)
  have := Nat.le_of_dvd (by decide : 0 < 2) d
  omega

def Split.CuspidalAt (s : Split N ℚ_[t])
    (R : Reciprocity F) (Γ : Subgroup L.H) (r : L.Place H) (ν : H →* Z) (S : Set H) : Prop :=
  ∀ (U : OpenSubgroup L.H) (cp : IsCompact (U : Set L.H)),
    (∀ g, integralGL (PadicInt.subring t) g → s.factor.incl g ∈ U) →
      ∀ [Fintype (Classes Γ U.toSubgroup)], ∃ recip : R.wild r.v →* Z,
        ∀ x : Classes Γ U.toSubgroup → K₂, x ≠ 0 → OrthogonalToNorms N x →
          ∀ a : N.primes U s.v r.v → K₂,
            (∀ q, hecke K₂ Γ U.toSubgroup (Norms.operator cp q).S x = a q • x) →
              Attached N R s.v r ν S cp recip x

theorem Split.standard_of_cuspidal {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} (P : Points B N)
    (h : s.CuspidalAt R P.diagonal.range r ν S)
    (A : AbelianInput R) (hp : AwayFromTwo s.v) (ct : Continuous s.field.symm)
    (localN : LocalNormMap N r ν) (hd : B.definite) (norm : B.NormTheorem)
    (compact : CompactSpace (N.ν.ker ⧸ P.normOne.range)) :
    s.StandardForms R P.diagonal.range r ν S := by
  intro U cp full
  have := P.finite_at_level compact hd norm U s.v
  let _ := Fintype.ofFinite (Classes P.diagonal.range U.toSubgroup)
  obtain ⟨recip,attach⟩ := h U cp full
  let E := {f : Classes P.diagonal.range U.toSubgroup → K₂ | Attached N R s.v r ν S cp recip f}
  choose ρ cont unr eigen agreement using fun f : E => f.property
  refine ⟨⟨E,Subtype.val,?_,ρ,cont,unr,eigen,recip,agreement⟩⟩
  rw [Subtype.range_val]
  apply Norms.separate (N := N) (p := s.v) (r := r.v) cp (squareFactors_range B P.diagonal)
  · rintro f ⟨χ,hχ⟩
    exact Submodule.subset_span (s := E) (hχ.attached P hd norm A hp (s.units ct full) localN)
  intro x ne orth a e
  exact Submodule.subset_span (s := E) (attach x ne orth a e)

end
end ACSP.LocalGroups
