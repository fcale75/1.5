import ACSP.PathClasses

/-! # A simply connected space from two open charts with path connected overlap -/
namespace ACSP.TwoCharts
open Set Topology Filter Path.Homotopic
noncomputable section
variable {X : Type} [TopologicalSpace X] {o x y : X}
local notation "Q" => Path.Homotopic.Quotient

theorem in_chart {U : Set X} (h : IsSimplyConnected U) (p q : Path x y)
    (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ U) : p.Homotopic q := by
  have hx : x ∈ U := p.source ▸ hp 0
  have hy : y ∈ U := p.target ▸ hp 1
  let lift (r : Path x y) (hr : ∀ t, r t ∈ U) : Path (⟨x,hx⟩ : U) ⟨y,hy⟩ :=
    ⟨⟨fun t => ⟨r t,hr t⟩,r.continuous.subtype_mk _⟩,Subtype.ext r.source,Subtype.ext r.target⟩
  have := h.simplyConnectedSpace
  exact (SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map
    ⟨Subtype.val,continuous_subtype_val⟩

theorem chart_rule {U : Set X} (h : IsSimplyConnected U) (p : ∀ z, Path o z)
    (stay : ∀ z ∈ U, ∀ t, p z t ∈ U) (hx : x ∈ U)
    (q : Path x y) (hq : ∀ t, q t ∈ U) :
    (Path.Homotopic.Quotient.mk (p x)).trans (.mk q) = Path.Homotopic.Quotient.mk (p y) := by
  rw [← Quotient.mk_trans,Path.Homotopic.Quotient.eq]
  apply in_chart h _ _ _ (stay y (q.target ▸ hq 1))
  intro t
  rw [Path.trans_apply]
  split
  · exact stay x hx _
  exact hq _

theorem simply_connected {U V : Set X} (u : IsOpen U) (v : IsOpen V)
    (cover : ∀ x, x ∈ U ∨ x ∈ V)
    (a : IsSimplyConnected U) (b : IsSimplyConnected V)
    (meet : IsPathConnected (U ∩ V)) : SimplyConnectedSpace X := by
  obtain ⟨o,ho⟩ := meet.nonempty
  have choose_path (z : X) : ∃ p : Path o z, (z ∈ U → ∀ t, p t ∈ U) ∧
      (z ∈ V → ∀ t, p t ∈ V) := by
    by_cases l : z ∈ U
    · by_cases r : z ∈ V
      · obtain ⟨p,h⟩ := meet.joinedIn o ho z ⟨l,r⟩
        exact ⟨p,fun _ t => (h t).1,fun _ t => (h t).2⟩
      obtain ⟨p,h⟩ := a.isPathConnected.joinedIn o ho.1 z l
      exact ⟨p,fun _ => h,fun hz => (r hz).elim⟩
    obtain ⟨p,h⟩ := b.isPathConnected.joinedIn o ho.2 z ((cover z).resolve_left l)
    exact ⟨p,fun hz => (l hz).elim,fun _ => h⟩
  choose p l r using choose_path
  let f := fun z => Path.Homotopic.Quotient.mk (p z)
  have e {x y : X} (q : Path x y) : (f x).trans (.mk q) = f y := by
    apply path_class
    intro z
    rcases cover z with hz|hz
    · exact ⟨U,u,hz,fun _ => chart_rule a p l hz⟩
    exact ⟨V,v,hz,fun _ => chart_rule b p r hz⟩
  apply simply_connected_iff_paths_homotopic'.mpr
  refine ⟨⟨⟨o⟩,fun x y => ⟨(p x).symm.trans (p y)⟩⟩,?_⟩
  intro x y s t
  have eq := congrArg (fun z => (f x).symm.trans z) ((e s).trans (e t).symm)
  apply Path.Homotopic.Quotient.eq.mp
  simpa only [← Quotient.trans_assoc,Quotient.symm_trans,Quotient.refl_trans] using eq

end
end ACSP.TwoCharts
