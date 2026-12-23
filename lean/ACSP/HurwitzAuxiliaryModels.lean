import ACSP.HurwitzFullDetection

/-! # Unary constituents at the one auxiliary place -/
namespace ACSP.Sp.Line.Perpendicular
open Balls Jacobi Matrix Filter Topology OddDivision Detection ClassSet Kernel Picard
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {G A T J : Type} [Group G] [TopologicalSpace G] [Group A]
    [TopologicalSpace A] [IsTopologicalGroup A] {p : A →* G}
    [Group T] [TopologicalSpace T]
    {P : J → Type} [∀ r, NontriviallyNormedField (P r)] [∀ r, CharZero (P r)]
    [∀ r, ProperSpace (P r)] [∀ r, TotallyDisconnectedSpace (P r)]
    {L : ∀ r, Local (Coeff 2) T (P r)} {Δ : Subgroup T}
    {a : FirstPlace p 2} {onto : Function.Surjective p} [CompactSpace p.ker]
    (b : Perpendicular a onto L Δ)
local notation "act" => Kernel.adelic (Coeff 2) onto (ker_inner p)

variable [Subsingleton a.I]

set_option maxHeartbeats 800000 in
theorem auxiliary_models (op : IsOpenMap p) (ex : a.Excludes onto) (l : a.I) :
    ContainsUnary ((act).comp (a.D l).incl) ((act).comp b.τ) (b.i l)
      (a.weil.models.weil rfl _ (b.axis l)).Ω := by
  have : NeBot (𝓝[≠] (0 : ℚ_[a.t] × (ℚ_[a.t] × ℚ_[a.t]))) := by
    have tend : Tendsto (fun i : ℕ => ((a.t : ℚ_[a.t])^i,(0 : ℚ_[a.t] × ℚ_[a.t]))) atTop
        (𝓝[≠] (0 : ℚ_[a.t] × (ℚ_[a.t] × ℚ_[a.t]))) := by
      apply tendsto_inf.mpr
      refine ⟨(padic_lim a.t).prodMk_nhds tendsto_const_nhds,tendsto_principal.mpr ?_⟩
      exact Eventually.of_forall fun i e => pow_ne_zero i (padic_nz a.t) (congrArg Prod.fst e)
    exact tend.neBot
  exact first_models (D := a.D l) (ρ := act) a.d.D a.t a.nonzero (padic_lim a.t)
    (fun y => (smooth_adelic onto op (ker_inner p) y).comp_continuous (a.ct l))
    (a.fixed onto l) (a.entire onto op ex l) (fun c => a.d.nz _ c.property) a.d.cover
    (a.weil.models.U rfl) (a.weil.models.origin rfl)
    (a.weil.models.weil rfl _ (b.axis l)) (b.first l)

end
end ACSP.Sp.Line.Perpendicular
