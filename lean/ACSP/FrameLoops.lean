import ACSP.FrameMotion

/-! # Moving a path or a loop into one fiber -/
namespace ACSP.FrameLift
open Set Topology Filter
noncomputable section
local notation "I" => unitInterval
variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
variable {π : E → X} (M : Motion π)

theorem Motion.motion_ct {T : Type} [TopologicalSpace T] {a b : T → X} {f : T → E}
    (ca : Continuous a) (cb : Continuous b) (cf : Continuous f)
    (h : ∀ t, (a t,b t) ∈ M.U) : Continuous (fun t => M.move (a t,b t) (f t)) :=
  M.ct.comp_continuous ((ca.prodMk cb).prodMk cf) (fun t => ⟨h t,trivial⟩)

include M in
theorem Motion.reach [PathConnectedSpace X] (e : E) (x : X) :
    ∃ b : E, Joined e b ∧ π b = x := by
  let p := PathConnectedSpace.somePath (π e) x
  let P := fun s => ∃ b : E, Joined e b ∧ π b = p s
  have start : P 0 := ⟨e,Joined.refl e,p.source.symm⟩
  suffices P 1 by simpa [P] using this
  apply M.propagate (fun z : I × Unit => p z.1) (p.continuous.comp continuous_fst) P start
  intro r s h hr
  obtain ⟨b,j,hb⟩ := hr
  let f := fun u => M.move (p r,p (Icc.convexComb r s u)) b
  have c : Continuous f := M.motion_ct continuous_const
    (p.continuous.comp (Icc.continuous_convexComb r s)) continuous_const (fun u => h u ())
  have z : f 0 = b := by simp [f,M.fixed]
  have endpt : π (f 1) = p s := by
    rw [show f 1 = M.move (p r,p s) b by simp [f]]
    exact M.lift _ _ (by simpa using h 1 ()) b hb
  exact ⟨f 1,j.trans ⟨⟨⟨f,c⟩,z,rfl⟩⟩,endpt⟩

include M in
theorem Motion.loop [SimplyConnectedSpace X] (cπ : Continuous π)
    {e : E} (p : Path e e) :
    ∃ q : Path e e, p.Homotopic q ∧ ∀ t, π (q t) = π e := by
  let H := (SimplyConnectedSpace.paths_homotopic (p.map cπ) (.refl (π e))).some
  let P := fun s : I => ∃ q : Path e e, p.Homotopic q ∧ ∀ t, π (q t) = H (s,t)
  have init : P 0 := ⟨p,.refl _,fun t => (H.map_zero_left t).symm⟩
  suffices P 1 by
    obtain ⟨q,hq,a⟩ := this
    exact ⟨q,hq,fun t => (a t).trans (H.map_one_left t)⟩
  apply M.propagate H H.continuous P init
  intro r s h hr
  obtain ⟨q,hq,a⟩ := hr
  let F := fun z : I × I => M.move (H (r,z.2),H (Icc.convexComb r s z.1,z.2)) (q z.2)
  have c : Continuous F := M.motion_ct
    (H.continuous.comp (continuous_const.prodMk continuous_snd))
    (H.continuous.comp (((Icc.continuous_convexComb r s).comp continuous_fst).prodMk continuous_snd))
    (q.continuous.comp continuous_snd) (fun z => h z.1 z.2)
  have fixed (u t : I) (ht : t ∈ ({0,1} : Set I)) : F (u,t) = q t := by
    unfold F
    rw [H.eq_fst r ht,H.eq_fst _ ht,M.fixed]
  let b : Path e e := ⟨⟨fun t => F (1,t),c.comp (continuous_const.prodMk continuous_id)⟩,
    (fixed 1 0 (.inl rfl)).trans q.source,(fixed 1 1 (.inr rfl)).trans q.target⟩
  have eq : q.Homotopic b := ⟨{
    toFun := F
    continuous_toFun := c
    map_zero_left := fun t => by change F (0,t) = q t; simp [F,M.fixed]
    map_one_left := fun _ => rfl
    prop' := fixed }⟩
  refine ⟨b,hq.trans eq,fun t => ?_⟩
  change π (F (1,t)) = _
  unfold F
  dsimp only
  rw [Icc.convexComb_one]
  exact M.lift _ _ (by simpa using h 1 t) _ (a t)

end
end ACSP.FrameLift
