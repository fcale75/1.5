import ACSP.UnaryAtSplit

/-!
# Classical eigenforms at the second split place

The characteristic-zero input is a basis of Hecke eigenforms at an
open level, with integral Galois representations, trace identities
and compatibility of local depth under determinant twists. Neither
the quadratic character nor a rank condition occurs in that input.
-/
namespace ACSP.LocalGroups
open NumberField IsDedekindDomain Matrix ClassSet OddDivision FiniteIdeles Hecke DoubleCoset
open Hermitian.QuaternionModel Sp.Line
open scoped NumberField.AdeleRing
noncomputable section
variable {F P k : Type} [Field F] [NumberField F] [Field P] [TopologicalSpace P] [Field k]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {R : Reciprocity F} {χ : 𝔸ᶠ[F]ˣ →* C2} {Γ : Subgroup L.H} {U : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)} {r : Split N P} {O : Subring P} {m : ℕ} {cp : IsCompact (U : Set L.H)}

structure SplitEigenforms (k : Type) [Field k] (N : Norms (F := F) L) (R : Reciprocity F)
    (Γ : Subgroup L.H) (p : HeightOneSpectrum (𝓞 F)) (r : Split N P)
    (O : Subring P) (m : ℕ)
    {U : OpenSubgroup L.H} (cp : IsCompact (U : Set L.H)) where
  K : Type
  [field : NormedField K]
  [ultra : IsUltrametricDist K]
  [zero : CharZero K]
  decay : ‖(2:K)‖ < 1
  σ : order K →+* k
  surj : Function.Surjective σ
  I : Type
  B : Module.Basis I K (Classes Γ U.toSubgroup → K)
  ρ : I → Galois F →* GL (Fin 2) (order K)
  cont : ∀ l a b, Continuous (fun g => (ρ l g).val a b)
  unram : ∀ l, R.inertia p ≤ (ρ l).ker
  eigen : ∀ l (q : N.primes U p r.v),
    hecke K Γ U.toSubgroup (Norms.operator cp q).S (B l) =
      ((ρ l (R.frob q.val)).val.trace).val • B l
  depth : ∀ l (n : ℕ), (∀ g ∈ R.wild r.v,
    GeneralLinearGroup.scalar _ (GeneralLinearGroup.det (ρ l g) ^ n) * ρ l g = 1) →
    B l ∘ DoubleCoset.mk Γ U.toSubgroup ∈ twistedDepth r.factor.incl GeneralLinearGroup.det (principalGL O m) K

attribute [instance] SplitEigenforms.field SplitEigenforms.ultra SplitEigenforms.zero

namespace SplitEigenforms
variable (E : SplitEigenforms k N R Γ p r O m cp) (C : Associated R χ)

def family (big : N.primes U p r.v ∈ Filter.cofinite)
    (ram : ∃ g ∈ R.inertia p, bit (C.η g) = true)
    {b : ℕ} (prime : b.Prime) (odd : Odd b) (over : (b : 𝓞 F) ∈ r.v.asIdeal) :
    GaloisFamily E.K E.I (N.primes U p r.v) where
  decay := E.decay
  Γ := Galois F
  frob q := R.frob q.val
  density := by
    apply (R.toFrobeniusPlaces.dense big).mono
    rintro g ⟨q,hq,e⟩
    exact ⟨⟨q,hq⟩,e⟩
  ρ := E.ρ
  cont := E.cont
  ε := C.η
  lc := C.lc
  atP := R.inertia p
  unram := E.unram
  ramified := ram
  wild := R.wild r.v
  cp := isCompact_iff_compactSpace.mp (R.closed r.v).isCompact
  odd H := by
    obtain ⟨m,h⟩ := R.powers r.v b prime over H
    rw [h]
    exact odd.pow

def spectrum (big : N.primes U p r.v ∈ Filter.cofinite)
    (ram : ∃ g ∈ R.inertia p, bit (C.η g) = true)
    {b : ℕ} (prime : b.Prime) (odd : Odd b) (over : (b : 𝓞 F) ∈ r.v.asIdeal)
    (sign : ∀ q : N.primes U p r.v, normSign N.ν χ (Norms.operator cp q).element =
      bit (C.η (R.frob q.val))) :
    ClassicalSpectrum k r.factor.incl GeneralLinearGroup.det (principalGL O m)
      Γ U.toSubgroup (normSign N.ν χ) (Norms.operator (N := N) (p := p) (r := r.v) cp) where
  K := E.K
  σ := E.σ
  surj := E.surj
  I := E.I
  P := E.family C big ram prime odd over
  sign := sign
  B := E.B
  eigen := E.eigen
  depth l n h := E.depth l n h

end SplitEigenforms
end
end ACSP.LocalGroups

