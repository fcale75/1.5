import ACSP.HeckeLiftParameter

/-! # The finite-level conclusion of Hamann–Lee 5.3 suffices on its own

Use the centre of the full Hecke algebra at this level. The level
can depend on the torus parameter. There is no uniform bound on the
depth in the argument and no semisimplicity requirement on cohomology. -/
namespace ACSP.Picard.Sim.Ball.PullSystem.Descent
open CosetInduction Filter LocalInertia Weil Generation
noncomputable section
set_option maxHeartbeats 1400000
attribute [local instance] WildTraceCenter.ringZ
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {B : ℕ → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    {S : PullSystem t I k B} (d : S.Descent) (spec : WildTraceCenter t I k)
local notation "G" => GroupAt ℚ_[t] I
local notation "H" q => hecke (fullLevel t I q) k
local notation "R" q => Subring.center (H q)

def vanishesAtIdeal (q : ℕ) (n : Ideal (R q)) [n.IsMaximal] : Prop :=
  letI : Module (R q) (B q) := Module.compHom (B q)
    (d.specializeLevel q (Subring.center (H q)).subtype)
  Subsingleton (LocalizedModule n.primeCompl (B q))

def vanishesAbove : Prop :=
  ∀ r : weil t →* Torus k I, WeilRegular r → (Set.range (diag.comp r)).Finite →
    (RingHom.ker (spec.eval (diag.comp r))).IsMaximal →
    ∃ᶠ q in atTop, ∀ n : Ideal (R q), ∀ [_hn : n.IsMaximal],
      n.comap (heckeCenterMap q spec.center) = RingHom.ker (spec.eval (diag.comp r)) →
        d.vanishesAtIdeal q n

theorem kill_outside (q : ℕ) (n : Ideal (R q)) [n.IsMaximal]
    (h : d.vanishesAtIdeal q n) (x : B q) :
    ∃ u : R q, u ∉ n ∧ d.heckeOp q u.val x = 0 := by
  let _ : Module (R q) (B q) := Module.compHom (B q)
    (d.specializeLevel q (Subring.center (H q)).subtype)
  have eq : LocalizedModule.mk x (1 : n.primeCompl) = LocalizedModule.mk (0 : B q) 1 :=
    (show Subsingleton (LocalizedModule n.primeCompl (B q)) from h).elim _ _
  obtain ⟨u,hu⟩ := LocalizedModule.mk_eq.mp eq
  rw [one_smul,one_smul,smul_zero] at hu
  exact ⟨u.val,u.property,hu⟩

theorem earlier {j q : ℕ} (le : q ≤ j) {x : B q} {f : G → k}
    (h : S.separates j (S.res q j le x) f) : S.separates q x f := by
  obtain ⟨J,fin,a,c,n,adm,zero,live⟩ := h
  have rel := (S.relation_iff (S.res q j le x) a c).mpr ⟨n,adm,zero⟩
  rw [S.inc_res le] at rel
  obtain ⟨w,hw,van⟩ := (S.relation_iff x a c).mp rel
  exact ⟨J,fin,a,c,w,hw,van,live⟩

set_option maxHeartbeats 2300000 in
theorem separates_of_ideals [Nonempty I] [IsAlgClosed k] (F : Type) [Field F] [Finite F]
    [Algebra F k] [Algebra.IsAlgebraic F k] (tk : (t:k) ≠ 0)
    (van : d.vanishesAbove spec) : S.separatesDistinct := by
  intro m χ lc dist
  apply Eventually.frequently
  filter_upwards with q
  intro x V _ _ σ sm irr y A eq fix
  subst χ
  obtain ⟨r,reg,lift⟩ := lift_parameter F spec tk sm irr A m dist
  obtain ⟨j,h,le⟩ := ((van r reg (finite_weil_torus F reg.smooth)
    (evaluation_maximal F _)).and_eventually (eventually_ge_atTop q)).exists
  have fixed : ∀ g ∈ fullLevel t I j, σ g y = y := fun g hg => fix g (full_anti le hg)
  obtain ⟨n,hn,same,ann⟩ := lift j fixed
  obtain ⟨u,hu,kill⟩ := d.kill_outside j n (h n same) (S.res q j le x)
  apply earlier le
  apply d.separates_of_operator j σ fixed A _ u.val kill
  intro zero
  exact hu (ann ((mem_vectorIdeal j σ fixed u).mpr zero))

end
end ACSP.Picard.Sim.Ball.PullSystem.Descent
