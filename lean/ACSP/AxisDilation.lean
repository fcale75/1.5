import ACSP.AxisRestriction

/-!
# Identifying the action on every pair of equal slices

For an even input, equality to a one-variable even function at z
gives the same equality at −z. Dilate a fixed extension of this
function until its values at both points and its transformed value
at z agree with the respective values at zero.
-/
namespace ACSP.Axis
open Weil Topology Filter
noncomputable section
variable {P Z k G : Type*} [Field k] [Group G]
    [Field P] [TopologicalSpace P] [AddCommGroup Z] [TopologicalSpace Z]

theorem exists_test_one (k Z : Type*) [Field k] [AddCommGroup Z] [TopologicalSpace Z]
    [LocallyCompactSpace Z] [T2Space Z] [TotallyDisconnectedSpace Z] :
    ∃ h : Schwartz k Z, h.val 0 = 1 := by
  classical
  obtain ⟨K,hK,intK,_⟩ := exists_compact_subset isOpen_univ (Set.mem_univ (0:Z))
  obtain ⟨U,cl,mem,inside⟩ :=
    loc_compact_Haus_tot_disc_of_zero_dim.exists_subset_of_mem_open intK isOpen_interior
  change IsClopen U at cl
  have cU := hK.of_isClosed_subset cl.1 (inside.trans interior_subset)
  let h := (LocallyConstant.const Z (1:k)).indicator cl
  have off (z) (hz : z ∉ U) : h z = 0 := LocallyConstant.indicator_of_notMem _ _ hz
  refine ⟨⟨h,h.isLocallyConstant,cU.of_isClosed_subset
    (h.isLocallyConstant.isOpen_fiber 0).isClosed_compl ?_⟩,LocallyConstant.indicator_of_mem _ _ mem⟩
  exact fun z hz => by_contra fun hn => hz (off z hn)

variable [Module P Z] [ContinuousSMul P Z]
    {ρ : G →* Schwartz k (P × Z) ≃ₗ[k] Schwartz k (P × Z)} {h : Schwartz k Z}

def Scales (ρ : G →* Schwartz k (P × Z) ≃ₗ[k] Schwartz k (P × Z)) : Prop :=
  ∀ (a : P), a ≠ 0 → ∀ f, ∃ w, (∀ t z, w.val (t,z) = f.val (t,a • z)) ∧
    ∀ g t z, (ρ g w).val (t,z) = (ρ g f).val (t,a • z)

theorem OnLine.slice (A : OnLine ρ) (one : h.val 0 = 1) (sc : Scales ρ)
    {p : P} (nz : p ≠ 0) (lim : Tendsto (fun n : ℕ => p^n) atTop (𝓝 0))
    (g : G) (w : Schwartz k (P × Z)) (z : Z) (y : EvenSpace k P)
    (same : ∀ t, w.val (t,z) = y.val t) (opp : ∀ t, w.val (t,-z) = y.val t) (t : P) :
    (ρ g w).val (t,z) = (A.action one g y).val t := by
  have tend (v : Z) : Tendsto (fun n : ℕ => p^n • v) atTop (𝓝 0) := by
    simpa using lim.smul (tendsto_const_nhds (x := v))
  have small (v : Z) : ∀ᶠ n : ℕ in atTop, h.val (p^n • v) = 1 := by
    rw [← one]
    exact (tend v).eventually ((IsLocallyConstant.iff_eventually_eq _).mp h.property.1 0)
  let f := sectionAt h y
  have lc : IsLocallyConstant (fun v => (ρ g f).val (t,v)) :=
    (ρ g f).property.1.comp_continuous (continuous_const.prodMk continuous_id)
  have eq : ∀ᶠ n : ℕ in atTop, (ρ g f).val (t,p^n • z) = (ρ g f).val (t,0) :=
    (tend z).eventually ((IsLocallyConstant.iff_eventually_eq _).mp lc 0)
  obtain ⟨n,hz,hn,e⟩ := ((small z).and ((small (-z)).and eq)).exists
  obtain ⟨u,ev,act⟩ := sc (p^n) (pow_ne_zero _ nz) f
  have a (s) : w.val (s,z) = u.val (s,z) := by
    rw [ev,same,section_apply,hz,mul_one]
  have b (s) : w.val (s,-z) = u.val (s,-z) := by
    rw [ev,opp,section_apply,hn,mul_one]
  rw [A.compare g w u z a b,act,e]
  rfl

end
end ACSP.Axis
