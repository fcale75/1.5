import ACSP.SurfaceFiniteAction

/-! # Finite-level vanishing implies vanishing in the full surface tower -/
namespace ACSP.Picard.Sim.Ball.LocalTower
open LocalInertia
noncomputable section
variable {I F k : Type} [Field F] [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
attribute [local instance] InductionSupport.ringZ InductionSupport.algZ
variable {A : LocalLevel t I → Type} [∀ U, AddCommGroup (A U)] [∀ U, Module k (A U)]
    (M : LocalTower t I k A) (P : InductionSupport t I k)


open Filter LocalLevel
open scoped Classical
local notation "towerZ" => Module.compHom M.Limit (P.center.act M.rep M.smooth)


theorem localized_of_finite (S : Submonoid P.Z)
    (h : ∃ᶠ n in atTop, ∃ a : M.FiniteAction P n, a.zero S) :
    letI : Module P.Z M.Limit := towerZ
    Subsingleton (LocalizedModule S M.Limit) := by
  let _ : Module P.Z M.Limit := towerZ
  have vanish (v : M.Limit) : ∃ z : S, z.val • v = 0 := by
    obtain ⟨U,b,rfl⟩ := Module.DirectLimit.exists_of v
    obtain ⟨n,⟨a,ha⟩,le⟩ := (h.and_eventually U.cofinal).exists
    obtain ⟨z,hz⟩ := a.kill ha (M.res U _ le b)
    rw [M.inc_res] at hz
    exact ⟨z,hz⟩
  have eq (x : LocalizedModule S M.Limit) : x = 0 := by
    induction x using LocalizedModule.induction_on with
    | _ v s =>
      obtain ⟨z,hz⟩ := vanish v
      rw [← LocalizedModule.zero_mk s]
      have e : z • v = 0 := hz
      exact LocalizedModule.mk_eq.mpr ⟨z,by rw [smul_zero,smul_zero,smul_comm z s,e,smul_zero]⟩
  exact ⟨fun x y => (eq x).trans (eq y).symm⟩

def finiteSurfaceVanishing : Prop :=
  ∀ φ : weil t →* GroupAt k I, IsLocallyConstant φ → (Set.range φ).Finite →
    semisimpleParameter φ → (∃ w : weil t, w.val.2 = 1 ∧ φ w ≠ 1) →
    (∃ η : Torus ℚ_[t] I →* kˣ, GenericRegular η ∧ φ = toralImage η) →
    ∀ m : Ideal P.Z, ∀ [_hm : m.IsMaximal], m = RingHom.ker (P.eval φ).toRingHom →
      ∃ᶠ n in atTop, ∃ a : M.FiniteAction P n, a.zero m.primeCompl


theorem finiteSurfaceVanishing.tower (h : M.finiteSurfaceVanishing P) :
    M.supportVanishing P := by
  intro φ lc fin ss ram tor m hm e
  exact M.localized_of_finite P m.primeCompl (h φ lc fin ss ram tor m e)

end
end ACSP.Picard.Sim.Ball.LocalTower
