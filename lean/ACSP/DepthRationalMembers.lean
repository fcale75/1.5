import ACSP.HurwitzCubicFactor

/-! # Testing the away condition on a tower -/
namespace ACSP.Sp.Parameter.Depth
open Kernel Levels Arithmetic
noncomputable section
variable {S G k : Type} [Group S] [Group G] [Field k] [TopologicalSpace G]
    [IsTopologicalGroup G]
    {δ : S →* G} {U : OpenSubgroup G} {W : Subgroup G}
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} {t : P}
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous Sp.symplectic_topology
variable [ProperSpace P] (H : Detection.Factor (GroupSp I P) G)
    (inc : Continuous H.incl) (pr : Continuous H.proj) (int : Integral O)
    (V₀ : OpenSubgroup G) (cp : IsCompact (V₀ : Set G)) (dense : DenseRange δ)

theorem atPlace_away (g : G) :
    g ∈ (atPlace H inc pr int V₀ cp dense).B ↔ H.outside g ∈ V₀ := Iff.rfl

end
end ACSP.Sp.Parameter.Depth

namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D]
    {B : QuaternionModel ℚ D} {L : LocalGroups (HeightOneSpectrum (𝓞 ℚ))}
    {P : LocalGroups.LocalNorms (F := ℚ) L}
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
namespace FiniteIsometries
open AmbientPlane.LocalActions ClassSet
variable {d : Fin 3 → ℚˣ} {V : OpenSubgroup (groups B d).H} {A : AuxiliaryPrimes B 2}
    {J : LocalAlgebras B P}
local notation "Q₀" => IsometryFactors.actions (factors B d) (standard B d)
local notation "G₀" => groups B d
local notation "π₀" => p (diagonal B d) V



variable {v : HeightOneSpectrum (𝓞 ℚ)}
local notation "Kᵥ" => v.adicCompletion ℚ
local notation "Oᵥ" => ValuationSubring.toSubring (v.adicCompletionIntegers ℚ)
variable (cp : IsCompact (V : Set (groups B d).H)) (dense : DenseRange (diagonal B d))
    (c : Integral B v)

theorem rational_away_test (g : (G₀).H) :
    g ∈ (oddTower (B := B) (V := V) (d := d) (v := v) cp dense c).B ↔ (secondPlace c d).factor.outside g ∈ V := by
  unfold oddTower
  exact Sp.Parameter.Depth.atPlace_away _ _ _ _ _ _ _ g

theorem rational_level_test {π : (Kᵥ)ˣ} (mem : π.val ∈ (Oᵥ)) (n : ℕ)
    (g : Form.group (B.hermitian d)) :
    g ∈ (oddTower (B := B) (V := V) (d := d) (v := v) cp dense c).gamma mem n ↔ (secondPlace c d).factor.outside (diagonal B d g) ∈ V ∧
      Sp.Parameter.Depth.Principal (Oᵥ) (π.val^n) ((secondPlace c d).factor.proj (diagonal B d g)) := by
  unfold oddTower
  exact Sp.Parameter.Depth.atPlace_member _ _ _ _ _ _ _ mem n g

end FiniteIsometries
end
end ACSP.Arithmetic
