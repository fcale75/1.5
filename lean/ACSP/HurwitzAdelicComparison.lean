import ACSP.HurwitzAdelicAction

/-! # The finite comparison from the rank assertion on global characters -/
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

variable [CharP k 2] [IsAlgClosed k] [PerfectRing k 2] [N.Normal]

theorem comparison (inv : InvertedCSP ρ M.place.incl.range U)
    (odd : Odd p) (classes : TwoClasses p) (T : Formulas (ZMod p) k)
    (D : OddDivision.Parameters k p) (rank : M.smallRank D) :
    Coordinates C T (other T) (onLevel R k) := by
  have := M.level_compact
  exact M.projection.finite_comparison (M.localAction k) (M.toQuotient k) odd
    classes T D (M.rank_bound inv D rank) (M.quotient_action k)

end AdelicLevel

end
end ACSP.Hurwitz.Arithmetic
