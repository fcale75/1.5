import ACSP.EvaluationLimit

/-!
# Equivariance by simultaneous approximation

To evaluate the translate at x lift the local element to b in the
arithmetic completion. Approximate b and x at the same time by rational
elements a and r. The conjugate a⁻¹ra is then close to b⁻¹xb. This
avoids making any choice of a homomorphic lift of the local factor.
-/
namespace ACSP.Inversion.Action
open Arithmetic Kernel Filter Topology OddTower
noncomputable section

variable {R G H k M Z Y : Type} [Group R] [Group G] [Group H] [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup Z] [Module k Z]
    [AddCommGroup Y] [Module k Y] {D : Evaluation k M Z} {A : Action D R}
    [TopologicalSpace G] [IsTopologicalGroup G] {ρ : R →* G} {U : OpenSubgroup G}
    {L W : Subgroup G} {ι : H →* G} {ω : H →* Y ≃ₗ[k] Y} {F : Y →ₗ[k] Z}

structure Transport (A : Action D R) (ρ : R →* G) (U : OpenSubgroup G) (L : Subgroup G)
    (ι : H →* G) (ω : H →* Y ≃ₗ[k] Y) (F : Y →ₗ[k] Z) : Prop where
  commute : ∀ h ∈ ι.range, ∀ u ∈ L, Commute h u
  level : ∀ y, ∃ W : Subgroup G, L ≤ W ∧ IsOpen (W : Set G) ∧ W ≤ U.toSubgroup ∧
    ∀ h : H, ∀ a : R, (ι h)⁻¹ * ρ a ∈ W →
      ∃ ha : a ∈ A.Δ, A.classes ⟨a,ha⟩ (F y) = F (ω h y)

omit [IsTopologicalGroup G] in
theorem Transport.levels (t : A.Transport ρ U L ι ω F) (y : Y) :
    ∃ W, L ≤ W ∧ A.Level ρ U W (F y) := by
  obtain ⟨W,sub,op,le,act⟩ := t.level y
  have fix (g : W.comap ρ) : ∃ h : g.val ∈ A.Δ, A.classes ⟨g.val,h⟩ (F y) = F y := by
    simpa using
      act 1 g.val (by rw [map_one,inv_one,one_mul]; exact g.property)
  exact ⟨W,sub,op,le,fun g hg => (fix ⟨g,hg⟩).choose,fun g => (fix g).choose_spec⟩

theorem Transport.compatible (t : A.Transport ρ U L ι ω F)
    {T : Y →ₗ[k] V (L.comap (p ρ U)) k}
    (real : ∀ y, A.Realizes ρ U (F y) (T y)) : Compatible ι ω T := by
  refine ⟨t.commute,?_⟩
  intro h b e y x
  let d := j ρ U
  let x' := move (p ρ U) t.commute b (show p ρ U b ∈ ι.range from ⟨h,e.symm⟩) x
  let l := (Near d b) ×ˢ (Near d x.val)
  have : NeBot (Near d b) := has_points (rational_dense _ _) _
  have : NeBot (Near d x.val) := has_points (rational_dense _ _) _
  have nb : Tendsto (fun u : R × R => d u.1) l (𝓝 b) := tendsto_comap.comp tendsto_fst
  have nx : Tendsto (fun u : R × R => d u.2) l (𝓝 x.val) := tendsto_comap.comp tendsto_snd
  have nc : Tendsto (fun u : R × R => u.1⁻¹*u.2*u.1) l (Near d x'.val) := by
    apply tendsto_comap_iff.mpr
    simp only [Function.comp_def,map_mul,map_inv]
    exact (nb.inv.mul nx).mul nb
  obtain ⟨W,sub,op,_,act⟩ := t.level y
  obtain ⟨B,subB,Hfix⟩ := t.levels y
  have cont := projection_continuous ρ (cosetAction ρ U)
  have ap : ∀ᶠ u : R × R in l, (ι h)⁻¹ * ρ u.1 ∈ W := by
    have m : (ι h)⁻¹ * p ρ U b ∈ W := by rw [e,inv_mul_cancel]; exact W.one_mem
    exact (tendsto_const_nhds.mul (cont.continuousAt.tendsto.comp nb)).eventually
      (op.eventually_mem m)
  have cp : ∀ᶠ u : R × R in l, ρ (u.1⁻¹*u.2*u.1) ∈ B :=
    nc.eventually (nearby (W := B.comap (p ρ U)) d (Hfix.op.preimage cont) x'.val (subB x'.property))
  have left : ∀ᶠ u : R × R in l, A.value u.2 (F (ω h y)) = (T (ω h y)).val x :=
    tendsto_snd.eventually (real _ x)
  have right := nc.eventually (real y x')
  obtain ⟨⟨a,r⟩,ha,hc,h₁,h₂⟩ := (ap.and (cp.and (left.and right))).exists
  obtain ⟨ma,eq⟩ := act h a ha
  have mc := Hfix.inside (show a⁻¹*r*a ∈ B.comap ρ from hc)
  have mr : r ∈ A.Δ := by
    simpa [mul_assoc] using A.Δ.mul_mem (A.Δ.mul_mem ma mc) (A.Δ.inv_mem ma)
  let u : A.Δ := ⟨a,ma⟩
  let v : A.Δ := ⟨r,mr⟩
  have fixed : A.classes (u⁻¹*v*u) (F y) = F y := Hfix.fix ⟨_,hc⟩
  exact h₁.symm.trans ((congrArg (A.value r) eq.symm).trans
    ((A.conjugate v u _ fixed).trans h₂))

theorem Transport.theta [TotallyDisconnectedSpace G] [Group.FG (lattice ρ U)] [CharP k 2]
    (t : A.Transport ρ U L ι ω F) (cp : IsCompact (U : Set G)) :
    ∃ T : Y →ₗ[k] V (L.comap (p ρ U)) k, Compatible ι ω T ∧
      ∀ y, A.Realizes ρ U (F y) (T y) := by
  obtain ⟨T,h⟩ := Action.theta cp F t.levels
  exact ⟨T,t.compatible h,h⟩

end
end ACSP.Inversion.Action
