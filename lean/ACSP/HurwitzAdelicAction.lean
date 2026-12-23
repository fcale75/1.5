import ACSP.HurwitzAdelicQuotient

/-! # Smoothness and absence of local fixed vectors for the arithmetic action -/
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

include M in
omit [T2Space B] [TotallyDisconnectedSpace Y] in
theorem compact_kernel : CompactSpace K₀ :=
  isCompact_iff_compactSpace.mp
    ((properties ρ U M.cp M.dense).2.2.isCompact_preimage (isCompact_singleton (x := 1)))

omit [T2Space B] [TotallyDisconnectedSpace Y] in
theorem smooth (x : Kernel.X T₀ K₀ k) :
    IsLocallyConstant (fun g => M.localAction k g x) := by
  have := M.compact_kernel
  exact (smooth_adelic M.onto (properties ρ U M.cp M.dense).2.1
    (ker_inner pr₀) x).comp_continuous M.cont

omit [T2Space B] in
theorem no_fixed (inv : InvertedCSP ρ M.place.incl.range U) (x : Kernel.X T₀ K₀ k)
    (hx : ∀ g, M.localAction k g x = x) : x = 0 := by
  have : Group.IsPerfect (GroupSp (Fin 3) ℚ_[p]) := Sp.perfect
  have h := central_after_inverting ρ U M.place M.cp M.dense inv
  exact M.place.no_fixed M.onto h x hx

open LocalModel

def smallRank (D : OddDivision.Parameters k p) : Prop :=
  ∀ x W, W.IsSymm → Sp.freq D.D.add (M.localAction k) W x → W.rank ≤ 1

omit [T2Space B] in
theorem rank_bound (inv : InvertedCSP ρ M.place.incl.range U)
    (D : OddDivision.Parameters k p) (rank : M.smallRank D) :
    RankBound D (M.localAction k) :=
  ⟨M.smooth,M.no_fixed inv,rank⟩

end AdelicLevel

end
end ACSP.Hurwitz.Arithmetic
