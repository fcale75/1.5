import ACSP.WildCompatibility
import ACSP.StableLattice
import ACSP.PadicReduction

/-!
# A spanning family of classical forms

The second local group can be either the units of a division algebra
or GL₂. Only the traces on wild inertia are used at the second place.
Stable lattices and a simultaneous eigenbasis are chosen in the proof.
-/
namespace ACSP.LocalGroups
open NumberField IsDedekindDomain Matrix ClassSet OddDivision FiniteIdeles Hecke DoubleCoset
open Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F H Z : Type} [Field F] [NumberField F] [Group H] [TopologicalSpace H]
    [CommGroup Z] [TopologicalSpace Z]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {R : Reciprocity F} {Γ : Subgroup L.H} {U : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)} {r : L.Place H} {cp : IsCompact (U : Set L.H)}
    {ν : H →* Z} {S : Set H}

structure AutomorphicForms (N : Norms (F := F) L) (R : Reciprocity F)
    (Γ : Subgroup L.H) (p : HeightOneSpectrum (𝓞 F)) (r : L.Place H)
    (ν : H →* Z) (S : Set H) {U : OpenSubgroup L.H} (cp : IsCompact (U : Set L.H)) where
  I : Type
  f : I → Classes Γ U.toSubgroup → PadicAlgCl 2
  span : Submodule.span (PadicAlgCl 2) (Set.range f) = ⊤
  ρ : I → Galois F →* GL (Fin 2) (PadicAlgCl 2)
  cont : ∀ l a b, Continuous (fun g => (ρ l g).val a b)
  unram : ∀ l, R.inertia p ≤ (ρ l).ker
  eigen : ∀ l (q : N.primes U p r.v),
    hecke (PadicAlgCl 2) Γ U.toSubgroup (Norms.operator cp q).S (f l) =
      (ρ l (R.frob q.val)).val.trace • f l
  recip : R.wild r.v →* Z
  local_trace : ∀ l, f l ∘ DoubleCoset.mk Γ U.toSubgroup ∈
    matching r.factor.incl ν S recip (fun g => (ρ l g.val).val.trace)

namespace AutomorphicForms
variable (E : AutomorphicForms N R Γ p r ν S cp)

theorem basis : ∃ (J : Type) (a : J → E.I)
    (B : Module.Basis J (PadicAlgCl 2) (Classes Γ U.toSubgroup → (PadicAlgCl 2))), ∀ l, B l = E.f (a l) := by
  obtain ⟨J,a,_,span,ind⟩ := exists_linearIndependent' (PadicAlgCl 2) E.f
  rw [E.span] at span
  exact ⟨J,a,Module.Basis.mk ind span.ge,fun l => Module.Basis.mk_apply _ _ _⟩

def integral (l : E.I) : IntegralModel (E.ρ l) := integralModel _ (E.cont l)

def lift (l : E.I) := (E.integral l).τ

theorem unram_lift (l : E.I) : R.inertia p ≤ (E.lift l).ker :=
  (E.unram l).trans (E.integral l).kernel.ge

theorem eigen_lift (l : E.I) (q : N.primes U p r.v) :
    hecke (PadicAlgCl 2) Γ U.toSubgroup (Norms.operator cp q).S (E.f l) =
      ((E.lift l (R.frob q.val)).val.trace).val • E.f l := by
  rw [lift,(E.integral l).trace]
  exact E.eigen l q

set_option maxHeartbeats 450000 in
theorem depth (l : E.I) (n : ℕ) (sc : ∀ g ∈ R.wild r.v,
    GeneralLinearGroup.scalar _ (GeneralLinearGroup.det (E.lift l g) ^ n) * E.lift l g = 1) :
    E.f l ∘ DoubleCoset.mk Γ U.toSubgroup ∈ twistedDepth r.factor.incl ν S (PadicAlgCl 2) := by
  have eq : (fun g : R.wild r.v => (order (PadicAlgCl 2)).subtype ((E.lift l).comp
      (R.wild r.v).subtype g).val.trace) = (fun g => (E.ρ l g.val).val.trace) :=
    funext fun g => (E.integral l).trace g.val
  have m := E.local_trace l
  rw [← eq] at m
  exact matching_twisted (j := r.factor.incl) (ν := ν) (S := S) (recip := E.recip)
    (ρ := (E.lift l).comp (R.wild r.v).subtype) (order (PadicAlgCl 2)).subtype n
    (fun g => sc g.val g.property) m

theorem division {D : Type} [NormedDivisionRing D] {v : L.Place Dˣ}
    (A : AutomorphicForms N R Γ p v (v.localNorm N) (principalUnits D) cp) :
    Nonempty (Eigenforms (AlgebraicClosure (ZMod 2)) N R Γ p v cp) := by
  obtain ⟨J,a,B,h⟩ := A.basis
  exact ⟨{
    K := PadicAlgCl 2
    decay := by simpa only [Nat.cast_ofNat] using padic_small 2
    σ := (padic_reduction 2).choose
    surj := (padic_reduction 2).choose_spec
    I := J
    B := B
    ρ := A.lift ∘ a
    cont := fun l => (A.integral (a l)).cont
    unram := fun l => A.unram_lift (a l)
    eigen := fun l q => by rw [h]; exact A.eigen_lift _ _
    depth := fun l n sc => by rw [h]; exact A.depth _ n sc }⟩

end AutomorphicForms

def Split.StandardForms {t : ℕ} [Fact t.Prime] (s : Split N ℚ_[t])
    (R : Reciprocity F) (Γ : Subgroup L.H) (r : L.Place H) (ν : H →* Z) (S : Set H) : Prop :=
  ∀ (U : OpenSubgroup L.H) (cp : IsCompact (U : Set L.H)),
    (∀ g, integralGL (PadicInt.subring t) g → s.factor.incl g ∈ U) →
      Nonempty (AutomorphicForms N R Γ s.v r ν S cp)

end
end ACSP.LocalGroups

