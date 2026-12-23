import ACSP.OddTowerRestriction
import ACSP.DepthCoordinatesGlobal

/-! # The local hypotheses in the oscillator argument, in arbitrary dimension -/
namespace ACSP.Sp.PlaneTest
open Kernel Arithmetic
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {I P k V : Type} [Fintype I] [DecidableEq I] [Field k]
    [NontriviallyNormedField P] [CharZero P] [AddCommGroup V] [Module k V]
    {ψ : P → kˣ} (add : ∀ a b, ψ (a+b) = ψ a * ψ b)

structure LocalRank (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (ρ : GroupSp I P →* V ≃ₗ[k] V) : Prop where
  smooth : ∀ x, IsLocallyConstant (fun g => ρ g x)
  fixed : ∀ x, (∀ g, ρ g x = x) → x = 0
  rank : ∀ x (M : Matrix I I P), M.IsSymm → frequency add ρ M x → M.rank ≤ 1

variable {S G : Type} [Group S] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] {δ : S →* G} {U : OpenSubgroup G}

theorem local_of_rank [Nonempty I]
    (cp : IsCompact (U : Set G)) (dense : DenseRange δ)
    (onto : Function.Surjective (p δ U)) (D : Detection.Factor (GroupSp I P) G)
    (ct : Continuous D.incl) (cen : Centrality (p δ U).ker (p δ U) D.incl.range)
    (rank : ∀ (x : X (GroupOf δ U) (p δ U).ker k) (M : Matrix I I P), M.IsSymm →
      frequency add ((Kernel.adelic k onto (ker_inner (p δ U))).comp D.incl) M x →
        M.rank ≤ 1) :
    LocalRank add ((Kernel.adelic k onto (ker_inner (p δ U))).comp D.incl) := by
  have := compact_kernel δ U cp
  have : Group.IsPerfect (GroupSp I P) := Sp.perfect
  have op := (properties δ U cp dense).2.1
  exact ⟨fun x => (smooth_adelic onto op (ker_inner (p δ U)) x).comp_continuous ct,
    D.no_fixed onto cen,rank⟩

end
end ACSP.Sp.PlaneTest
