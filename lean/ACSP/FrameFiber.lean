import ACSP.FrameLoops

/-! # Simple connectedness by fixing one vector -/
namespace ACSP.FrameLift
open Set Topology Filter
noncomputable section
local notation "I" => unitInterval
variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
variable {π : E → X} (M : Motion π)

open Path.Homotopic

theorem change_base {o e : E} (a : Path o e)
    (h : ∀ p : Path o o, p.Homotopic (.refl o)) (q : Path e e) :
    q.Homotopic (.refl e) := by
  let u := Path.Homotopic.Quotient.mk a
  let v := Path.Homotopic.Quotient.mk q
  have m : (u.trans v).trans u.symm = .refl o := by
    simpa only [u,v,Quotient.mk_trans,Quotient.mk_symm,Quotient.mk_refl] using
      (Path.Homotopic.Quotient.eq.mpr (h ((a.trans q).trans a.symm)))
  have f := congrArg (fun z => u.symm.trans (z.trans u)) m
  apply Path.Homotopic.Quotient.eq.mp
  rw [Quotient.mk_refl]
  rw [Quotient.trans_assoc (u.trans v),Quotient.symm_trans,Quotient.trans_refl,
    ← Quotient.trans_assoc,Quotient.symm_trans,Quotient.refl_trans,
    Quotient.refl_trans,Quotient.symm_trans] at f
  exact f

include M in
theorem Motion.simply [SimplyConnectedSpace X] (cπ : Continuous π) (o : E)
    (fiber : IsSimplyConnected {e | π e = π o}) : SimplyConnectedSpace E := by
  have join (e : E) : Joined o e := by
    obtain ⟨b,j,h⟩ := M.reach e (π o)
    obtain ⟨q,_⟩ := fiber.isPathConnected.joinedIn o rfl b h
    exact Joined.trans ⟨q⟩ j.symm
  have null (p : Path o o) : p.Homotopic (.refl o) := by
    obtain ⟨q,hq,a⟩ := M.loop cπ p
    exact hq.trans (TwoCharts.in_chart fiber q _ a (fun _ => rfl))
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨⟨⟨o⟩,fun x y => (join x).symm.trans (join y)⟩,?_⟩
  intro x
  obtain ⟨a⟩ := join x
  exact change_base a null

end
end ACSP.FrameLift
