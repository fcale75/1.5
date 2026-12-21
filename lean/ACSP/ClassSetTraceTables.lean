import ACSP.FiniteTraceQuotient
import ACSP.TwistAverageGalois

/-! # A criterion on the Hecke eigenvalues of the definite class sets -/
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
variable (P : Points B N)
local notation "G" => P.diagonal.range
local notation "Y" => Classes (G) V.toSubgroup → K₂


open OddDivision Picard
attribute [local instance] PrimeTopology.field PrimeTopology.charZero

open TracePrecision

def ClassSetTables (r : L.Place Dˣ) : Prop :=
  ∀ (V : OpenSubgroup L.H) (cv : IsCompact (V : Set L.H))
    (div : DivisionLevel r.factor V.toSubgroup) [Fintype (Classes (G) V.toSubgroup)]
    (a : N.primes V r.v r.v → K₂) (f : Classes (G) V.toSubgroup → K₂),
    f ∈ cuspSpace (r := r) N (G) cv a → f ≠ 0 → CentralEigen P f →
    (¬ ∀ d ∈ principalUnits D, r.localNorm N d = 1 → localAction (G) K₂ div.normalizes d f = f) →
    FiniteTables a ∧ UnitPrimes a

theorem tables_iff (ord : N.StandardAlmostEverywhere) (odd : (2 : 𝓞 F) ∉ r.v.asIdeal) :
    ClassSetTables P r ↔ TraceProjectiveGalois P r := by
  constructor
  · intro h V cv div fin a f cusp nf cent moved
    obtain ⟨tbl,u⟩ := h V cv div a f cusp nf cent moved
    exact (tbl.traces ord cv).attach u ord cv nf cusp.2
  intro h V cv div fin a f cusp nf cent moved
  have att : AttachedAtLevel a := h V cv div a f cusp nf cent moved
  obtain ⟨test,u⟩ := att.tests ord cv odd
  exact ⟨test.tables,u⟩

end
end ACSP.LocalGroups
