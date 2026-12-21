import ACSP.ParityLocalForms
import ACSP.SeriesTraceAt

/-! # One global quotient for the local comparisons at all auxiliary primes -/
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


variable (U : AtReduction J R) {W Z : Submodule (Coeff 2) (P.norms.ν.ker → Coeff 2)}
    {A E G : Set (HeightOneSpectrum (𝓞 F))} {ε : TwoLines.Quadratic (Galois F)}

variable (Y : L.Box)

variable (reg : ∀ q : A, regularAt B q.val) (m : A → ℕ)
    (lev : ∀ q : A, Y.U q.val = localLevel J d (reg q).2.some (m q))


open Hecke
local notation "K₂" => PadicAlgCl 2
local notation "Γ₀" => J.points.diagonal.range
local notation "V₀" => withScalars J.points.scalar Y.level.toSubgroup
variable (σ : order (PadicAlgCl 2) →+* Coeff 2)
    (f : forms J Y) (a : away S E → PadicAlgCl 2)


variable (ρ : Galois F →* GL (Fin 2) (order (PadicAlgCl 2)))

def PrincipalComparison : Prop :=
  ∀ Q : SimpleQuotient (regular L.H K₂) (pullClass Γ₀ V₀ K₂ f), ∀ l : A,
    letI : TopologicalSpace (chosen J d reg l).P :=
      inferInstanceAs (TopologicalSpace (l.val.adicCompletion F))
    TwoLines.SeriesTraceAt Q (chosen J d reg l) (inc J d reg l)
      ρ (C.decomposition l.val) (localWild C l.val)

set_option maxHeartbeats 290000 in
theorem PrincipalComparison.transfer (one : ∀ q : A, degreeOne q.val) (nz : f ≠ 0)
    (h : PrincipalComparison J d C Y reg f ρ) :
    ∀ l : A, Nonempty (TwoLines.LocalTransfer (chosen J d reg l) f (inc J d reg l) σ
      ((GeneralLinearGroup.map σ).comp ρ) (C.decomposition l.val) (localWild C l.val)) := by
  intro l
  let : TopologicalSpace (chosen J d reg l).P :=
    inferInstanceAs (TopologicalSpace (l.val.adicCompletion F))
  let : IsTopologicalRing (chosen J d reg l).P :=
    inferInstanceAs (IsTopologicalRing (l.val.adicCompletion F))
  let : T2Space (chosen J d reg l).P :=
    inferInstanceAs (T2Space (l.val.adicCompletion F))
  let : TotallyDisconnectedSpace (chosen J d reg l).P :=
    inferInstanceAs (TotallyDisconnectedSpace (l.val.adicCompletion F))
  let : CompactSpace (chosen J d reg l).O :=
    FiniteIdeles.local_compact l.val
  refine TwoLines.transfer_at (f := f) (v := chosen J d reg l) (inc := inc J d reg l)
    (ρ := ρ) (j := C.decomposition l.val) (I := localWild C l.val) σ ?_ nz ?_ ?_ ?_ (fun Q => h Q l)
  · exact Subgroup.isOpen_mono le_sup_right Y.level.isOpen
  · exact (secondGL (reg l).2.some d J).inc
  · exact rational_uniformizer J d (reg l).2.some (reg l).1 (one l).1 (one l).2.1
  · have lim : Tendsto (fun n : ℕ => (uniformizer l.val).val^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Valued.toNormedField.norm_lt_one_iff.mpr (small l.val))
    exact lim

end AtOdd
end FiniteIsometries
end
end ACSP.Arithmetic
