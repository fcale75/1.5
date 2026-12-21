import ACSP.FiniteBettiCenter

/-! # Passing between finite-level and tower localization

A numerator in the tower is represented at every sufficiently deep
level. A denominator killing a representative there kills its image.
The converse uses injectivity of pullback to the tower.
-/
namespace ACSP.Picard.Sim.Ball.PullSystem.Descent
open Filter
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {A : ℕ → Type} [∀ q, AddCommGroup (A q)] [∀ q, Module k (A q)]
    {S : PullSystem t I k A} (d : S.Descent) (P : SpectralData t I k)
attribute [local instance] SpectralData.ringZ

theorem pull_act {q n : ℕ} {a : GroupAt ℚ_[t] I}
    (h : Admits n q a) (z : P.Z) (x : A q) :
    S.pull h (d.levelAct P q z x) = d.levelAct P n z (S.pull h x) := by
  apply d.inj n
  rw [d.inc_act,← S.apply_inc h,← S.apply_inc h,d.inc_act]
  exact P.center.commutes S.rep S.smooth z a _

def finiteZero (θ : P.Z →+* k) (n : ℕ) : Prop :=
  letI : Module P.Z (A n) := Module.compHom (A n) (d.levelAct P n)
  Subsingleton (LocalizationAt θ (A n))

def finiteVanishing : Prop :=
  ∀ η : Torus ℚ_[t] I →* kˣ, GenericRegular η →
    (∃ w ∈ LocalInertia.weilWild t, torusParameter η w ≠ 1) →
      ∃ᶠ n in atTop, d.finiteZero P (P.eval (toralImage η)) n

theorem localized_iff (θ : P.Z →+* k) :
    letI : Module P.Z S.Limit := Module.compHom S.Limit (P.center.act S.rep S.smooth)
    Subsingleton (LocalizationAt θ S.Limit) ↔ ∃ᶠ n in atTop, d.finiteZero P θ n := by
  let _ : Module P.Z S.Limit := Module.compHom S.Limit (P.center.act S.rep S.smooth)
  constructor
  · intro h
    apply Filter.Eventually.frequently
    filter_upwards with n
    let _ : Module P.Z (A n) := Module.compHom (A n) (d.levelAct P n)
    let f : A n →ₗ[P.Z] S.Limit := {
      toFun := S.inc n
      map_add' := map_add _
      map_smul' := d.inc_act P n }
    exact localized_injection θ f (d.inj n) h
  intro zero
  have kill (x : LocalizationAt θ S.Limit) : x = 0 := by
    induction x using LocalizedModule.induction_on with
    | _ v s =>
      obtain ⟨q,y,rfl⟩ := Module.DirectLimit.exists_of v
      obtain ⟨n,hn,le⟩ := (zero.and_eventually (eventually_ge_atTop q)).exists
      let _ : Module P.Z (A n) := Module.compHom (A n) (d.levelAct P n)
      let f : A n →ₗ[P.Z] S.Limit := {
        toFun := S.inc n
        map_add' := map_add _
        map_smul' := d.inc_act P n }
      have eq : LocalizedModule.mk (S.res q n le y) s = LocalizedModule.mk (0 : A n) s :=
        (show Subsingleton (LocalizationAt θ (A n)) from hn).elim _ _
      obtain ⟨a,ha⟩ := LocalizedModule.mk_eq.mp eq
      have h := congrArg f ha
      change f (a.val • s.val • S.res q n le y) = f (a.val • s.val • 0) at h
      simp only [map_smul,map_zero] at h
      change LocalizedModule.mk (S.inc q y) s = 0
      rw [← S.inc_res le,← LocalizedModule.zero_mk s]
      exact LocalizedModule.mk_eq.mpr ⟨a,h⟩
  exact ⟨fun x y => (kill x).trans (kill y).symm⟩

theorem finite_iff : d.finiteVanishing P ↔ P.vanishes S := by
  unfold finiteVanishing SpectralData.vanishes
  exact ⟨fun h η gen wild => (d.localized_iff P _).mpr (h η gen wild),
    fun h η gen wild => (d.localized_iff P _).mp (h η gen wild)⟩

end
end ACSP.Picard.Sim.Ball.PullSystem.Descent
