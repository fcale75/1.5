import ACSP.HurwitzSinglePlace
import ACSP.Perpendicular

/-! # Detection on the full quotient, keeping both split components fixed -/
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

theorem detect_entire (op : IsOpenMap p) (l : a.I) (r : J) :
    DetectTwo ((act).comp b.τ) (b.i l) ((act).comp (b.E r).incl)
      (restrictX (Coeff 2) b.ct b.square) := by
  intro x nx
  obtain ⟨z,hz,hz',seen⟩ := remove_two act (smooth_adelic onto op (ker_inner p))
    (a.D l) (b.E r) (a.cd l) (b.ce r) (b.de l r) (b.ed l r)
    _ x (b.near l r x nx)
  refine ⟨(act z).toLinearMap,?_,?_,seen⟩
  · intro g y
    change act z (act (b.τ (b.i l g)) y) = act (b.τ (b.i l g)) (act z y)
    rw [← b.first,← LinearEquiv.mul_apply,(Commute.map (hz _) act).eq,LinearEquiv.mul_apply]
  intro g y
  change act z (act ((b.E r).incl g) y) = act ((b.E r).incl g) (act z y)
  rw [← LinearEquiv.mul_apply,(Commute.map (hz' _) act).eq,LinearEquiv.mul_apply]

end
end ACSP.Sp.Line.Perpendicular
