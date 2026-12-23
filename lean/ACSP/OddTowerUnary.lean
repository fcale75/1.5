import ACSP.OddTowerRankBound
import ACSP.HurwitzAuxiliaryModels

/-! # Finding the unary model without losing a prescribed vector condition -/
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


set_option maxHeartbeats 1400000 in
theorem unary_meeting (op : IsOpenMap p) (ex : a.Excludes onto)
    (Z : Submodule (Coeff 2) (X A p.ker (Coeff 2)))
    (inv : ∀ i g, ∀ y ∈ Z, (act) ((a.D i).incl g) y ∈ Z)
    (v : X A p.ker (Coeff 2)) (nz : v ≠ 0) (mem : v ∈ Z) :
    ∃ l : a.I, ∃ M : Submodule (Coeff 2) (X A p.ker (Coeff 2)),
      ∃ stable : ∀ g y, y ∈ M → (act) g y ∈ M,
      (∃ y : M, y ≠ 0 ∧ y.val ∈ Z) ∧
      let μ := Shear.restrict (act) M stable
      ContainsUnary (μ.comp (a.D l).incl) (μ.comp b.τ) (b.i l)
        (a.weil.models.weil rfl _ (b.axis l)).Ω := by
  have : NeBot (𝓝[≠] (0 : ℚ_[a.t] × (ℚ_[a.t] × ℚ_[a.t]))) := by
    have tend : Tendsto (fun i : ℕ => ((a.t : ℚ_[a.t])^i,(0 : ℚ_[a.t] × ℚ_[a.t]))) atTop
        (𝓝[≠] (0 : ℚ_[a.t] × (ℚ_[a.t] × ℚ_[a.t]))) := by
      apply tendsto_inf.mpr
      refine ⟨(padic_lim a.t).prodMk_nhds tendsto_const_nhds,tendsto_principal.mpr ?_⟩
      exact Eventually.of_forall fun i e => pow_ne_zero i (padic_nz a.t) (congrArg Prod.fst e)
    exact tend.neBot
  let _ := a.d.D.compact
  have sm (l : a.I) (y : X A p.ker (Coeff 2)) :
      IsLocallyConstant (fun g => (act) ((a.D l).incl g) y) :=
    (smooth_adelic onto op (ker_inner p) y).comp_continuous (a.ct l)
  obtain ⟨l,M,⟨y,hy,zy,ny⟩,stable,rank⟩ := a.factors.choose_meeting (act)
    a.d.D.add Z inv a.t (padic_nz a.t) a.nonzero (padic_lim a.t) (integral_compact a.d.D.O)
    (integral_units a.d.D.O a.t (padic_lim a.t)) a.d.D.lc sm ex v nz mem
  refine ⟨l,M,stable,⟨⟨y,hy⟩,fun h => ny (congrArg Subtype.val h),zy⟩,?_⟩
  let μ := Shear.restrict (act) M stable
  exact first_models (D := a.D l) (ρ := μ) a.d.D a.t a.nonzero (padic_lim a.t)
    (smooth_restriction stable _ (sm l)) (fixed_restriction stable _ (a.fixed onto l))
    rank (fun c => a.d.nz _ c.property) a.d.cover (a.weil.models.U rfl)
    (a.weil.models.origin rfl) (a.weil.models.weil rfl _ (b.axis l)) (b.first l)

end
end ACSP.Sp.Line.Perpendicular
