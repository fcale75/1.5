import ACSP.ParityClassical
import ACSP.HeckeSpan
import ACSP.NormReciprocity

/-! # Good Hecke operators at a product level -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
namespace FiniteIsometries
open AmbientPlane.LocalActions

open TwoLines FiniteIdeles

namespace AtOdd
variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (good : ∀ q : S, regularAt B q.val)
    (C : FiniteIdeles.Reciprocity F) {R : ReductionAtTwo B r}
    (M : (Galois F →* GL (Fin 2) (Coeff 2)) → Prop)

variable (U : AtReduction J R) {W Z : Submodule (Coeff 2) (P.norms.ν.ker → Coeff 2)}
    {A E G : Set (HeightOneSpectrum (𝓞 F))} {ε : TwoLines.Quadratic (Galois F)}

variable (Y : L.Box)


def regularOff (E : Set Pl) : Prop :=
  ∀ w ∉ E, Y.U w = L.K w ∧ regularAt B w ∧ ∀ b : Integral B w, standardAt J d b

omit [NumberField F] in
theorem full (e : Y.U v = L.K v) : L.Full Y.level v where
  proj _ hx := e ▸ hx v
  incl g hg := (Y.incl_mem g).mpr (e.symm ▸ hg)

def standard (c : Integral B v) (s : standardAt J d c) : LocalGroups.Standard L v (P.norms.n v) where
  chart := (secondGL c d J).chart
  integral := s
  det g := Units.ext ((secondGL c d J).det g)

variable (hr : r ∈ E) (un : regularOff J d Y E)

def primeAt (hr : r ∈ E) (un : regularOff J d Y E) (q : away S E) :
    P.norms.primes Y.level r r := by
  refine ⟨q.val.val,?_⟩
  obtain ⟨e,ok,st⟩ := un q.val.val q.property
  have ne : q.val.val ≠ r := fun h => q.property (h.symm ▸ hr)
  exact ⟨⟨standard J d ok.2.some (st _)⟩,(awayFromTwo_iff _).mpr ok.1,
    ne,ne,full Y e⟩

def reps (q : away S E) : Finset L.H :=
  (LocalGroups.Norms.operator Y.level_compact (primeAt J d S Y hr un q)).S

theorem rep_support (q : away S E) {g : L.H} (hg : g ∈ reps J d S Y hr un q) :
    g ∈ (L.factor q.val.val).incl.range := by
  let Q := LocalGroups.Norms.operator Y.level_compact (primeAt J d S Y hr un q)
  obtain ⟨u,rfl⟩ := Q.support hg
  exact (L.factor q.val.val).incl.range.mul_mem ⟨Q.v.proj u.val,rfl⟩ ⟨Q.a,rfl⟩

theorem rep_apart (q : away S E) {g : L.H} (hg : g ∈ reps J d S Y hr un q)
    (hv : v ∈ E) (z : L.G v) : Commute g ((L.factor v).incl z) := by
  obtain ⟨u,rfl⟩ := rep_support J d S Y hr un q hg
  exact (L.factor q.val.val).apart _ _ (L.disjoint (show q.val.val ≠ v from fun h => q.property (h.symm ▸ hv)) z)

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

