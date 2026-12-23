import ACSP.HurwitzRankEverywhere
import ACSP.AxisSetup

/-! # The rank assertion on the quaternionic plane over the rationals -/
namespace ACSP.Arithmetic
open Topology Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision Kernel Picard
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {D G : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D]
    [CharZero D] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TotallyDisconnectedSpace G] [T2Space G]
    {B : QuaternionModel ℚ D} {d : Fin 3 → ℚˣ} {ρ : (B.hermitian d).group →* G}
    {U : OpenSubgroup G}
open Balls Sp.Line Filter
variable {T J : Type} [Group T] [TopologicalSpace T]
    {P : J → Type} [∀ r, NontriviallyNormedField (P r)] [∀ r, CharZero (P r)]
    [∀ r, ProperSpace (P r)] [∀ r, TotallyDisconnectedSpace (P r)]
    {L : ∀ r, Local (Coeff 2) T (P r)} {Δ : Subgroup T} {u : UnitarySetup ρ U 2}

set_option maxHeartbeats 1300000 in
theorem AxisSetup.rank_at (s : AxisSetup u L Δ)
    (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (h₁ : d 1 = 1) (h₂ : d 2 = 1) (norms : SumOfNorms D)
    (onto : Function.Surjective (p ρ U)) (r : J) :
    ∀ x M, M.IsSymm → freq (L r).d.add
      ((Kernel.adelic (Coeff 2) onto (ker_inner (p ρ U))).comp (s.E r).incl) M x → M.rank ≤ 1 := by
  have := compact_kernel ρ U cp
  let : Subsingleton u.first.I := inferInstanceAs (Subsingleton (ℚ →ₐ[ℚ] ℚ_[u.t]))
  let l : u.first.I := Algebra.ofId ℚ ℚ_[u.t]
  let b := s.perpendicular cp dense h₁ h₂ norms onto
  exact b.entire_rank (properties ρ U cp dense).2.1 (u.excludes cp dense h₁ h₂ onto) l r

end
end ACSP.Arithmetic
