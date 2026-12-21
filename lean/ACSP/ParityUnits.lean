import ACSP.ParityLocalParts
import ACSP.ParitySplitSet

/-! # The factors away from the level and the compact subgroup above two -/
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
variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ) (β : Dˣ)
    {W Z : Submodule (Coeff 2) (P.norms.ν.ker → Coeff 2)}
    {A : Set (HeightOneSpectrum (𝓞 F))}


structure AtReduction (R : ReductionAtTwo B r) where
  U : OpenSubgroup (L.G r)
  cp : IsCompact (U : Set (L.G r))
  scalars : Set.MapsTo (J.scalar r) (localUnits r) U
  full : ∀ u : (P.norms.n r).ker, u.val ∈ U → u.val ∈ (R.localInclusion J).range

theorem component_unit (z : 𝔸ᶠ[F]ˣ) (hz : z ∈ (FiniteIdeles.integral F).units) (w : Pl) :
    component w z ∈ localUnits w := by
  rw [Submonoid.mem_units_iff] at hz
  exact ⟨hz.1 w,hz.2 w⟩

def fixes (P : LocalGroups.LocalNorms (F := F) L)
    (W : Submodule (Coeff 2) (P.norms.ν.ker → Coeff 2)) (w : Pl) : Prop :=
  ∀ y : (P.norms.n w).ker, y.val ∈ L.K w → ∀ a ∈ W, (P.norms.part w).incl y ∈ periods a

theorem fixes_almost (fd : FiniteDimensional (Coeff 2) W)
    (le : W ≤ Balls.functions (Coeff 2) J.points.normOne.range) :
    ∀ᶠ w : Pl in cofinite, fixes P W w := by
  obtain ⟨O,op,one,fix⟩ := common_period J fd le
  filter_upwards [L.contains_integral op one] with w hw
  exact fun y hy => fix _ (hw _ hy)

structure UnramifiedAt (W Z : Submodule (Coeff 2) (P.norms.ν.ker → Coeff 2)) (w : Pl) : Prop where
  reg : RegularAt J d β W w
  first : fixes P W w
  second : fixes P Z w
  scalars : Set.MapsTo (J.scalar w) (localUnits w) (L.K w)

theorem unramified_almost (R : ReductionAtTwo B r)
    (le : W ≤ Balls.functions (Coeff 2) J.points.normOne.range)
    (lz : Z ≤ Balls.functions (Coeff 2) J.points.normOne.range)
    (pair : Balls.Paired (R.withSigns J) W Z) :
    ∀ᶠ w : Pl in cofinite, UnramifiedAt J d β W Z w := by
  filter_upwards [regular_almost J d β pair.first.finite le,fixes_almost J pair.first.finite le,
    fixes_almost J pair.second.finite lz,J.scalar_integral] with w ok a b s
  exact ⟨ok,a,b,s⟩

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

