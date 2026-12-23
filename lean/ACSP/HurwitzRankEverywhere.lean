import ACSP.HurwitzAuxiliaryModels

/-! # Propagation from one auxiliary prime to each specified second place -/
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
theorem entire_rank (op : IsOpenMap p) (ex : a.Excludes onto) (l : a.I) (r : J) :
    ∀ x M, M.IsSymm → freq (L r).d.add ((act).comp (b.E r).incl) M x → M.rank ≤ 1 := by
  apply second_rank (b.auxiliary_models op ex l) (b.detect_entire op l r)
    (fun x => (smooth_adelic onto op (ker_inner p) x).comp_continuous b.cτ) ?_
    (fun g h => ((a.D l).apart g _ (b.de l r h)).map act)
    (fun g => congrArg act (b.second r g)) (L r).axis
    (fun x => (smooth_adelic onto op (ker_inner p) x).comp_continuous (b.ei r))
    _ (L r).d.lc (L r).m (L r).nonzero (L r).lim (b.tests l r)
  intro δ h y
  obtain ⟨z,eq,comm⟩ := b.rational δ h
  rw [MonoidHom.comp_apply,← eq]
  exact rational_fixed onto b.ct b.square z comm y

end
end ACSP.Sp.Line.Perpendicular
