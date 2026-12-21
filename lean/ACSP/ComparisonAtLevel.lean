import ACSP.AbsoluteSpectrum
import ACSP.DefiniteArithmetic

/-! # The comparison needed at a single level of the definite quaternion group

This separates the use of the Hecke operators on class functions from
the choice of an integral lift of these operators.
-/
namespace ACSP.LocalGroups
open NumberField IsDedekindDomain Matrix ClassSet OddDivision FiniteIdeles Hecke
open Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F D : Type} [Field F] [NumberField F] [NormedDivisionRing D]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {R : Reciprocity F} {Γ : Subgroup L.H} {U : OpenSubgroup L.H}
    {t : ℕ} [Fact t.Prime] {s : Split N ℚ_[t]} {r : L.Place Dˣ}

def Split.ComparisonAt (s : Split N ℚ_[t]) (R : Reciprocity F) (Γ : Subgroup L.H)
    (r : L.Place Dˣ) (U : OpenSubgroup L.H) : Prop :=
  ∀ {T : Type} [Group T] (e : T →* L.H) (i : Sp.Line.SL ℚ_[t] →* T)
    (u : T) (d : Dˣ) (χ : 𝔸ᶠ[F]ˣ →* C2) (C : Associated R χ),
    (∀ g, s.factor.incl (SpecialLinearGroup.toGL g) = e (i g)) →
    (∀ x ∈ U, s.factor.proj x = 1 → normSign N.ν χ x = false) →
    Sign e Γ (normSign N.ν χ) → (∀ g, u*i g = i g*u) →
    N.primes U s.v r.v ∈ Filter.cofinite → (∃ g ∈ R.inertia s.v, bit (C.η g) = true) →
    ∀ {l : ℕ}, l.Prime → Odd l → (l : 𝓞 F) ∈ r.v.asIdeal → ‖(l : D)‖ < 1 →
    Finite (Classes Γ U.toSubgroup) → DivisionLevel r.factor U.toSubgroup →
    r.factor.incl d = e u → d ∈ principalUnits D → N.ν (e u) = 1 →
      ClassSet.Arithmetic (Coeff 2) e i u Γ U.toSubgroup (normSign N.ν χ)

theorem Eigenforms.comparison {cp : IsCompact (U : Set L.H)}
    (forms : Eigenforms (Coeff 2) N R Γ s.v r cp) : s.ComparisonAt R Γ r U := by
  intro T grp e i u d χ C atSL trivial sgn _ good ram l prime odd over _ fin div eq hd norm
  let spec := forms.spectrum C good ram prime odd over
    (Split.sign_at_good (p := s) (r := r) C trivial cp)
  let fam := s.family r (e := e) (i := i) atSL trivial cp spec
  have normal := div.normalizes d
  rw [eq] at normal
  exact (fam.division fin sgn eq normal).arithmetic hd eq norm

end
end ACSP.LocalGroups
