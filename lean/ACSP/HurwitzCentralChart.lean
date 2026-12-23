import ACSP.HurwitzChartComparison

/-! # The local fixed vector criterion needs only centrality after inversion -/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
open Sp FiniteModel FiniteModel.Blocks Inflation
variable {G : Type} [Group G]

open Sp.Parameter LevelSpace Levels Kernel CentralRestriction ACSP.Hurwitz.Integral Topology Filter
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
variable {p : ℕ} [Fact p.Prime] {N : Subgroup H}
    {R : Reduction N G} {C : CentralQuotient (ZMod p) G}
    {B : Type}
    [Group B] [TopologicalSpace B] [T2Space B] {L : LinearLift R C}


open ACSP.Arithmetic Detection
variable {S Y : Type} [Group S] [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    [T2Space Y] [TotallyDisconnectedSpace Y] {ρ : S →* Y} {U : OpenSubgroup Y}
local notation "Λ" => ACSP.Arithmetic.lattice ρ U
local notation "pr₀" => ACSP.Arithmetic.p ρ U

namespace AdelicLevel
variable (M : AdelicLevel L ρ U B)
local notation "E₀" => ACSP.Arithmetic.level ρ U
local notation "K₀" => MonoidHom.ker (ACSP.Arithmetic.p ρ U)
local notation "T₀" => GroupOf ρ U
variable {k : Type} [Field k]

variable {P : Type} [Field P] [TopologicalSpace P] [IsTopologicalRing P]
    (j : Factor (GroupSp (Fin 3) P) Y) (e : ℚ_[p] ≃+* P)
    (charts : RankTransfer.Compatible e M.place.incl j.incl)
    {φ : P → kˣ} (T : CharacterData φ)
    (low : ∀ x W, W.IsSymm → Sp.freq T.add
      ((Kernel.adelic k M.onto (ker_inner (ACSP.Arithmetic.p ρ U))).comp j.incl) W x → W.rank ≤ 1)


variable [N.Normal] [CharP k 2] [IsAlgClosed k] [PerfectRing k 2]

include charts low in
theorem comparison_of_central_chart (ct : Continuous e.symm)
    (cen : Centrality K₀ pr₀ j.incl.range)
    (odd : Odd p) (classes : TwoClasses p) (W : Formulas (ZMod p) k) :
    Coordinates C W (other W) (onLevel R k) := by
  have ne : 2 ≠ p := by
    obtain ⟨m,hm⟩ := odd
    omega
  obtain ⟨D⟩ := OddDivision.parameters (k := k) ne
  have : Group.IsPerfect (GroupSp (Fin 3) ℚ_[p]) := Sp.perfect
  have central : Centrality K₀ pr₀ M.place.incl.range := by
    rw [RankTransfer.same_factor e _ _ charts]
    exact cen
  have := M.level_compact
  apply M.projection.finite_comparison (M.localAction k) (M.toQuotient k) odd
    classes W D _ (M.quotient_action k)
  exact ⟨M.smooth,M.place.no_fixed M.onto central,M.small_of_chart j e charts T low ct D⟩

end AdelicLevel

end
end ACSP.Hurwitz.Arithmetic
