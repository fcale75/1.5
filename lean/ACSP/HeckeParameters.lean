import ACSP.HeckeSpan
import ACSP.AutomorphicForms
import ACSP.ClassicalAtSplit

/-!
# The arithmetic input for individual eigenforms

At the first auxiliary prime use only unramifiedness. At the second
use only the traces on wild inertia. No choice of basis or integral
structure is part of this hypothesis.
-/
namespace ACSP.LocalGroups
open NumberField IsDedekindDomain Matrix ClassSet OddDivision FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F H Z : Type} [Field F] [NumberField F] [Group H] [TopologicalSpace H]
    [CommGroup Z] [TopologicalSpace Z]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {R : Reciprocity F} {Γ : Subgroup L.H} {U : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)} {r : L.Place H} {cp : IsCompact (U : Set L.H)}
    {ν : H →* Z} {S : Set H}
local notation "K₂" => PadicAlgCl 2

def Parameters (N : Norms (F := F) L) (R : Reciprocity F)
    (Γ : Subgroup L.H) (p : HeightOneSpectrum (𝓞 F)) (r : L.Place H)
    (ν : H →* Z) (S : Set H) {U : OpenSubgroup L.H} (cp : IsCompact (U : Set L.H)) : Prop :=
  ∃ recip : R.wild r.v →* Z, ∀ f : Classes Γ U.toSubgroup → K₂, f ≠ 0 →
    ∀ χ : N.primes U p r.v → K₂,
    (∀ q, hecke K₂ Γ U.toSubgroup (Norms.operator cp q).S f = χ q • f) →
    ∃ ρ : Galois F →* GL (Fin 2) K₂, (∀ a b, Continuous (fun g => (ρ g).val a b)) ∧
      R.inertia p ≤ ρ.ker ∧ (∀ q, χ q = (ρ (R.frob q.val)).val.trace) ∧
      f ∘ DoubleCoset.mk Γ U.toSubgroup ∈
        matching r.factor.incl ν S recip (fun g => (ρ g.val).val.trace)

theorem Parameters.forms (h : Parameters N R Γ p r ν S cp)
    (sq : SquareFactors Γ) (fin : Finite (Classes Γ U.toSubgroup)) :
    Nonempty (AutomorphicForms N R Γ p r ν S cp) := by
  obtain ⟨recip,attach⟩ := h
  let E := {f : Classes Γ U.toSubgroup → K₂ | f ≠ 0 ∧ ∃ χ : N.primes U p r.v → K₂,
    ∀ q, hecke K₂ Γ U.toSubgroup (Norms.operator cp q).S f = χ q • f}
  choose χ eig using fun f : E => f.property.2
  choose ρ cont unr tr matching using fun f : E => attach f.val f.property.1 (χ f) (eig f)
  refine ⟨⟨E,Subtype.val,?_,ρ,cont,unr,?_,recip,matching⟩⟩
  · rw [Subtype.range_val]
    exact Norms.span cp sq (N := N) (p := p) (r := r.v)
  intro f q
  rw [← tr f q]
  exact eig f q

variable {t : ℕ} [Fact t.Prime]

def Split.ParametersAt (s : Split N ℚ_[t])
    (R : Reciprocity F) (Γ : Subgroup L.H) (r : L.Place H) (ν : H →* Z) (S : Set H) : Prop :=
  ∀ (U : OpenSubgroup L.H) (cp : IsCompact (U : Set L.H)),
    (∀ g, integralGL (PadicInt.subring t) g → s.factor.incl g ∈ U) →
      Parameters N R Γ s.v r ν S cp

theorem Split.standard_of_parameters {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} (P : Points B N) {s : Split N ℚ_[t]}
    (h : s.ParametersAt R P.diagonal.range r ν S)
    (hd : B.definite) (norm : B.NormTheorem)
    (compact : CompactSpace (N.ν.ker ⧸ P.normOne.range)) :
    s.StandardForms R P.diagonal.range r ν S := by
  intro U cp full
  exact (h U cp full).forms (squareFactors_range B P.diagonal)
    (P.finite_at_level compact hd norm U s.v)

end
end ACSP.LocalGroups
