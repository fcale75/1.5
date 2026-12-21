import ACSP.DoubleQuotientDescent
import ACSP.HeckeSeparation

/-! # Localization at the same principal level under Betti comparison

The smooth center acts on both towers. Its specialization on the
second tower acts on ordinary cohomology of the double quotient.
A numerator from the first tower survives at exactly the same ideals
as its image at finite level, even for an injective comparison. -/
namespace ACSP.Picard.Sim.Ball.FiniteComparison
open Filter CosetInduction
noncomputable section
variable {I k Z : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I] [CommRing Z]
    {A : ℕ → Type} [∀ q, AddCommGroup (A q)] [∀ q, Module k (A q)]
    {S : PullSystem t I k A}
    {B : ℕ → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    {T : PullSystem t I k B} (f : FiniteComparison S T)
    (d : S.Descent) (e : T.Descent) (C : SmoothCenter (GroupAt ℚ_[t] I) k Z)
    (θ : Z →+* k)

def centralOp (q : ℕ) : Z →+* hecke (fullLevel t I q) k :=
  specialize (fullLevel t I q) C (full_open q)

theorem inc_central (q : ℕ) (z : Z) (y : B q) :
    T.inc q (e.specializeLevel q (centralOp C q) z y) = C.act T.rep T.smooth z (T.inc q y) :=
  (e.apply_operate q (centralOp C q z) y).trans
    (fixed_action (fullLevel t I q) (full_open q) C T.rep T.smooth z
      (v := T.inc q y) (fun _ hg => T.fixed hg y)).symm

include d in
theorem central_zero_iff (q : ℕ) (z : Z) (x : A q) :
    C.act S.rep S.smooth z (S.inc q x) = 0 ↔
      e.specializeLevel q (centralOp C q) z (f.map q (full_neat_pro q) x) = 0 := by
  have inj₁ (v : S.Limit) : v = 0 ↔ f.limitMap v = 0 :=
    (f.limitMap_injective d).eq_iff.symm.trans (by rw [map_zero])
  have inj₂ (y : B q) : y = 0 ↔ T.inc q y = 0 :=
    (e.inj q).eq_iff.symm.trans (by rw [map_zero])
  rw [inj₁,inj₂,inc_central e C,C.natural S.rep T.rep S.smooth T.smooth f.limitMap f.limitMap_action,
    f.limitMap_inc]

include d f in
theorem tower_zero (van : ∃ᶠ q in atTop, e.localizedZero q (centralOp C q) θ) :
    letI : Module Z S.Limit := Module.compHom S.Limit (C.act S.rep S.smooth)
    Subsingleton (LocalizationAt θ S.Limit) := by
  let _ : Module Z S.Limit := Module.compHom S.Limit (C.act S.rep S.smooth)
  have kill (v : S.Limit) : ∃ a : denominators θ, a.val • v = 0 := by
    obtain ⟨q,x,rfl⟩ := Module.DirectLimit.exists_of v
    obtain ⟨n,hn,le⟩ := (van.and_eventually (eventually_ge_atTop q)).exists
    let _ : Module Z (B n) := Module.compHom (B n) (e.specializeLevel n (centralOp C n))
    let y := f.map n (full_neat_pro n) (S.res q n le x)
    have h : LocalizedModule.mk y (1 : denominators θ) = LocalizedModule.mk (0 : B n) 1 :=
      (show Subsingleton (LocalizationAt θ (B n)) from hn).elim _ _
    obtain ⟨a,ha⟩ := LocalizedModule.mk_eq.mp h
    rw [one_smul,one_smul,smul_zero] at ha
    refine ⟨a,?_⟩
    change C.act S.rep S.smooth a.val (S.inc q x) = 0
    rw [← S.inc_res le]
    exact (f.central_zero_iff d e C n a.val _).mpr ha
  have zero (u : LocalizationAt θ S.Limit) : u = 0 := by
    induction u using LocalizedModule.induction_on with
    | _ v s =>
      obtain ⟨a,ha⟩ := kill v
      rw [← LocalizedModule.zero_mk s]
      refine LocalizedModule.mk_eq.mpr ⟨a,?_⟩
      rw [smul_comm a s,show a • v = 0 from ha,smul_zero,smul_zero]
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

include d in
theorem finite_zero (onto : ∀ q, Function.Surjective (f.map q (full_neat_pro q)))
    (van : letI : Module Z S.Limit := Module.compHom S.Limit (C.act S.rep S.smooth)
           Subsingleton (LocalizationAt θ S.Limit)) (q : ℕ) :
    e.localizedZero q (centralOp C q) θ := by
  let _ : Module Z S.Limit := Module.compHom S.Limit (C.act S.rep S.smooth)
  let _ : Module Z (B q) := Module.compHom (B q) (e.specializeLevel q (centralOp C q))
  have zero (u : LocalizationAt θ (B q)) : u = 0 := by
    induction u using LocalizedModule.induction_on with
    | _ v s =>
      obtain ⟨x,rfl⟩ := onto q v
      have h : LocalizedModule.mk (S.inc q x) (1 : denominators θ) =
          LocalizedModule.mk (0 : S.Limit) 1 := van.elim _ _
      obtain ⟨a,ha⟩ := LocalizedModule.mk_eq.mp h
      rw [one_smul,one_smul,smul_zero] at ha
      have kill : a • f.map q (full_neat_pro q) x = 0 :=
        (f.central_zero_iff d e C q a.val x).mp ha
      rw [← LocalizedModule.zero_mk s]
      refine LocalizedModule.mk_eq.mpr ⟨a,?_⟩
      rw [smul_comm a s,kill,smul_zero,smul_zero]
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

end
end ACSP.Picard.Sim.Ball.FiniteComparison
