import ACSP.TransferredParameter
import ACSP.TameTraceTransfer

/-! # Separating the good Euler factors from local compatibility -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
open QuadraticForms Weil HeightOneSpectrum
local notation "K₂" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
open OddDivision Picard
attribute [local instance] PrimeTopology.field PrimeTopology.charZero



open LocalInertia

/-- The part of the data of a parallel weight two eigenform used here.
Membership in a specified family of systems is a separate hypothesis. -/
structure HeckeDataAt (v : HeightOneSpectrum (𝓞 F)) where
  good : Set (HeightOneSpectrum (𝓞 F))
  almost : ∀ᶠ q in cofinite, q ∈ good
  a : HeightOneSpectrum (𝓞 F) → ℂ
  central : HeightOneSpectrum (𝓞 F) → ℂˣ
  localData : InertialData (v.adicCompletion F)

namespace HeckeDataAt
variable {v : HeightOneSpectrum (𝓞 F)} (S : HeckeDataAt v) (e : K₂ ≃+* ℂ)

def polynomial (q : HeightOneSpectrum (𝓞 F)) : Polynomial ℂ :=
  Polynomial.X ^ 2 - Polynomial.C (S.a q) * Polynomial.X +
    Polynomial.C ((q.asIdeal.absNorm : ℂ) * (S.central q).val)

def atGood (ρ : Galois F →* GL (Fin 2) K₂) : Prop :=
  (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
  ∀ q ∈ S.good, (R).inertia q ≤ ρ.ker ∧
    (ρ ((R).frob q)).val.charpoly.map e.toRingHom = S.polynomial q

/-- At the bad place even a second realization with matching traces
at almost all places suffices. No Euler factor, inertia dimension or
conductor of a Galois representation is required. -/
def atWild : Prop :=
  ∃ τ : Galois F →* GL (Fin 2) K₂,
    (∀ i j, Continuous (fun g => (τ g).val i j)) ∧
    (∀ᶠ q in cofinite, e (τ ((R).frob q)).val.trace = S.a q) ∧
    ∀ w : wild (v.adicCompletion F), (S.localData.wildAction w).val.trace =
      e (τ ((R).decomposition v w.val)).val.trace

variable {S e} {ρ : Galois F →* GL (Fin 2) K₂}

theorem atGood.values (h : S.atGood e ρ) {q : HeightOneSpectrum (𝓞 F)} (hq : q ∈ S.good) :
    e (ρ ((R).frob q)).val.trace = S.a q ∧
    e (ρ ((R).frob q)).val.det = (q.asIdeal.absNorm : ℂ) * (S.central q).val := by
  have eq := (h.2 q hq).2
  rw [Matrix.charpoly_fin_two,polynomial] at eq
  have z := congrArg (Polynomial.eval (0 : ℂ)) eq
  have o := congrArg (Polynomial.eval (1 : ℂ)) eq
  simp at z o
  exact ⟨by linear_combination z - o,z⟩

theorem atGood.tame (h : S.atGood e ρ) (localMatch : S.atWild e)
    (tame : (R).wild v ≤ ρ.ker) :
    ∀ w, (S.localData.wildAction w).val.trace = 2 := by
  obtain ⟨τ,ct,tr,matchAt⟩ := localMatch
  have agree : ∀ᶠ q in cofinite, (τ ((R).frob q)).val.trace = (ρ ((R).frob q)).val.trace := by
    filter_upwards [tr,S.almost] with q ht hq
    exact e.injective (ht.trans (h.values hq).1.symm)
  intro w
  have kill : ρ ((R).decomposition v w.val) = 1 :=
    MonoidHom.mem_ker.mp (tame ⟨w.val,w.property,rfl⟩)
  rw [matchAt,same_frobenius_trace h.1 ct agree,kill,Units.val_one,Matrix.trace_one,
    Fintype.card_fin,Nat.cast_ofNat,map_ofNat]

end HeckeDataAt
end
end ACSP.LocalGroups
