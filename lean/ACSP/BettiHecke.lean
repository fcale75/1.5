import ACSP.FiniteBettiLocalization
import ACSP.HeckeCenterAction

/-! # The finite sum of pullbacks giving the action at principal level

Work at a common refinement where all the translations in the
support give maps to the original quotient. There the Hecke action
is a sum of pullbacks. Injectivity makes this a test at finite level.
-/
namespace ACSP.Picard.Sim.Ball.PullSystem.Descent
open Filter CosetInduction
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {A : ℕ → Type} [∀ q, AddCommGroup (A q)] [∀ q, Module k (A q)]
    {S : PullSystem t I k A} (d : S.Descent) (P : SpectralData t I k) (q : ℕ)
attribute [local instance] SpectralData.ringZ
local notation "G" => GroupAt ℚ_[t] I
local notation "K" => fullLevel t I q
local notation "w" => coefficients (K) P.center (full_open q)

theorem pull_formula (z : P.Z) :
    ∀ᶠ n in atTop, ∃ e : q ≤ n,
      ∃ h : ∀ i : (w z).support, Admits n q i.val.out,
        ∀ x, S.res q n e (d.levelAct P q z x) =
          ∑ i : (w z).support, w z i.val • S.pull (h i) x := by
  have common : ∀ᶠ n in atTop, ∀ i : (w z).support, Admits n q i.val.out :=
    eventually_all.mpr fun i => Admits.deep q i.val.out
  filter_upwards [eventually_ge_atTop q,common] with n e h
  refine ⟨e,h,fun x => d.inj n ?_⟩
  rw [S.inc_res,d.inc_act,map_sum]
  have fix (a : G) (ha : a ∈ K) : S.rep a (S.inc q x) = S.inc q x := S.fixed ha _
  have eq := finite_formula (K) (full_open q) P.center S.rep S.smooth z fix
    (fun i => i.out) (fun i => QuotientGroup.out_eq' i)
  rw [eq,← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,← S.apply_inc (h i)]
  rfl

def killedByPullbacks (S : PullSystem t I k A) (P : SpectralData t I k)
    (q : ℕ) (z : P.Z) (x : A q) : Prop :=
  let c := coefficients (fullLevel t I q) P.center (full_open q) z
  ∃ n, ∃ h : ∀ i : c.support, Admits n q i.val.out,
    ∑ i : c.support, c i.val • S.pull (h i) x = 0

theorem killed_iff (z : P.Z) (x : A q) :
    killedByPullbacks S P q z x ↔ d.levelAct P q z x = 0 := by
  constructor
  · rintro ⟨n,h,eq⟩
    apply d.inj q
    rw [d.inc_act,map_zero]
    have fix (a : G) (ha : a ∈ K) : S.rep a (S.inc q x) = S.inc q x := S.fixed ha _
    rw [finite_formula (K) (full_open q) P.center S.rep S.smooth z fix
      (fun i => i.out) (fun i => QuotientGroup.out_eq' i),← Finset.sum_attach]
    have hf := congrArg (S.inc n) eq
    rw [map_sum,map_zero] at hf
    refine Eq.trans ?_ hf
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,← S.apply_inc (h i)]
    rfl
  intro eq
  obtain ⟨n,e,h,formula⟩ := (d.pull_formula P q z).exists
  exact ⟨n,h,by rw [← formula x,eq,map_zero]⟩

theorem finite_zero_iff (θ : P.Z →+* k) :
    d.finiteZero P θ q ↔
      ∀ x : A q, ∃ z : P.Z, θ z ≠ 0 ∧ killedByPullbacks S P q z x := by
  let _ : Module P.Z (A q) := Module.compHom (A q) (d.levelAct P q)
  constructor
  · intro zero x
    have eq : LocalizedModule.mk x (1 : denominators θ) = LocalizedModule.mk (0 : A q) 1 :=
      (show Subsingleton (LocalizationAt θ (A q)) from zero).elim _ _
    obtain ⟨a,h⟩ := LocalizedModule.mk_eq.mp eq
    rw [one_smul,one_smul,smul_zero] at h
    exact ⟨a.val,a.property,(d.killed_iff P q a.val x).mpr h⟩
  intro van
  have kill (y : LocalizationAt θ (A q)) : y = 0 := by
    induction y using LocalizedModule.induction_on with
    | _ x s =>
      obtain ⟨z,hz,h⟩ := van x
      let a : denominators θ := ⟨z,hz⟩
      have zero : a • x = 0 := (d.killed_iff P q z x).mp h
      rw [← LocalizedModule.zero_mk s]
      refine LocalizedModule.mk_eq.mpr ⟨a,?_⟩
      rw [smul_comm a s,zero,smul_zero,smul_zero]
  exact ⟨fun x y => (kill x).trans (kill y).symm⟩

def heckeVanishing (S : PullSystem t I k A) (P : SpectralData t I k) : Prop :=
  ∀ η : Torus ℚ_[t] I →* kˣ, GenericRegular η →
    (∃ g ∈ LocalInertia.weilWild t, torusParameter η g ≠ 1) →
      ∃ᶠ n in atTop, ∀ x : A n, ∃ z : P.Z,
        P.eval (toralImage η) z ≠ 0 ∧ killedByPullbacks S P n z x

theorem hecke_iff : heckeVanishing S P ↔ d.finiteVanishing P := by
  unfold heckeVanishing finiteVanishing
  simp only [d.finite_zero_iff]

end
end ACSP.Picard.Sim.Ball.PullSystem.Descent
