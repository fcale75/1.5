import ACSP.HeckeReciprocity

/-!
# The classical eigenforms and their absolute Galois representations

The basis, integral representations, trace identities and local depth
compatibility are external inputs. They do not involve the auxiliary
quadratic character. The latter is attached by reciprocity afterwards.
-/
namespace ACSP.LocalGroups
open NumberField IsDedekindDomain Matrix ClassSet OddDivision FiniteIdeles Hecke DoubleCoset
open Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F D k : Type} [Field F] [NumberField F] [NormedDivisionRing D] [Field k]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {R : Reciprocity F} {χ : 𝔸ᶠ[F]ˣ →* C2} {Γ : Subgroup L.H} {U : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)} {r : L.Place Dˣ} {cp : IsCompact (U : Set L.H)}

def Place.localNorm (r : L.Place Dˣ) (N : Norms (F := F) L) :=
  (N.n r.v).comp r.chart.toMulEquiv.toMonoidHom

theorem Place.depth (r : L.Place Dˣ) (N : Norms (F := F) L) (K : Type) [Field K] :
    twistedDepth r.factor.incl (r.localNorm N) (principalUnits D) K ≤
      twistedDepth r.factor.incl (N.ν.comp r.factor.incl) (principalUnits D) K := by
  apply Submodule.span_le.mpr
  rintro f ⟨W,hf,st,irr,v,hv,nz,lc,δ,hδ⟩
  refine Submodule.subset_span ⟨W,hf,st,irr,v,hv,nz,lc,δ.comp (component r.v),?_⟩
  intro g hg
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,N.at_place]
  have eq : (r.factor.incl g) r.v = r.chart g := (L.factor r.v).left (r.chart g)
  rw [eq]
  exact hδ g hg

structure Eigenforms (k : Type) [Field k] (N : Norms (F := F) L) (R : Reciprocity F)
    (Γ : Subgroup L.H) (p : HeightOneSpectrum (𝓞 F)) (r : L.Place Dˣ)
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
    B l ∘ DoubleCoset.mk Γ U.toSubgroup ∈ twistedDepth r.factor.incl (r.localNorm N) (principalUnits D) K

attribute [instance] Eigenforms.field Eigenforms.ultra Eigenforms.zero

namespace Eigenforms
variable (E : Eigenforms k N R Γ p r cp) (C : Associated R χ)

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
    ClassicalSpectrum k r.factor.incl (N.ν.comp r.factor.incl) (principalUnits D)
      Γ U.toSubgroup (normSign N.ν χ) (Norms.operator (N := N) (p := p) (r := r.v) cp) where
  K := E.K
  σ := E.σ
  surj := E.surj
  I := E.I
  P := E.family C big ram prime odd over
  sign := sign
  B := E.B
  eigen := E.eigen
  depth l n h := r.depth N _ (E.depth l n h)

end Eigenforms
end
end ACSP.LocalGroups
