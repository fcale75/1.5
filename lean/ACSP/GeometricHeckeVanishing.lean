import ACSP.GeometricHeckeParameter
import ACSP.HeckeIdealVanishing

/-! # The finite-level vanishing input with geometric Frobenius

Changing reciprocity does not change the family of ideals. In fact,
to exclude a class it suffices to use only the parameters of explicit
torus characters. The place and the character can determine the level. -/
namespace ACSP.Picard.Sim.Ball.PullSystem.Descent
open CosetInduction Filter LocalInertia Weil Generation
noncomputable section
set_option maxHeartbeats 1400000
attribute [local instance] WildTraceCenter.ringZ ParabolicCenter.ringZ
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {B : ℕ → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    {S : PullSystem t I k B} (d : S.Descent) (P : ParabolicCenter t I k)
local notation "G" => GroupAt ℚ_[t] I
local notation "H" q => hecke (fullLevel t I q) k
local notation "R" q => Subring.center (H q)


def geometricVanishing : Prop :=
  ∀ r : weil t →* Torus k I, WeilRegular r → (Set.range (diag.comp r)).Finite →
    (RingHom.ker (P.eval (diag.comp r))).IsMaximal →
    ∃ᶠ q in atTop, ∀ n : Ideal (R q), ∀ [_hn : n.IsMaximal],
      n.comap (heckeCenterMap q P.center) = RingHom.ker (P.eval (diag.comp r)) →
        d.vanishesAtIdeal q n

theorem geometric_iff :
    d.geometricVanishing P ↔ d.vanishesAbove P.wild := by
  have e (r : weil t →* Torus k I) :
      P.wild.eval (diag.comp r) = P.eval (diag.comp r⁻¹) := by
    change P.eval (dualGroup.comp (diag.comp r)) = _
    rw [dual_torus_parameter]
  have im (r : weil t →* Torus k I) (fin : (Set.range (diag.comp r)).Finite) :
      (Set.range (diag.comp r⁻¹)).Finite := by
    rw [← dual_torus_parameter,MonoidHom.coe_comp,Set.range_comp]
    exact fin.image _
  unfold vanishesAbove
  simp only [e]
  constructor
  · intro van r reg fin
    exact van r⁻¹ reg.inverse (im r fin)
  intro van r reg fin
  have h := van r⁻¹ reg.inverse (im r fin)
  rw [show r⁻¹⁻¹ = r from inv_inv r] at h
  exact h

def characterVanishing : Prop :=
  ∀ η : Torus ℚ_[t] I →* kˣ, GenericRegular η → WeilRegular (torusParameter η⁻¹) →
    (Set.range (toralImage η⁻¹)).Finite →
    (RingHom.ker (P.eval (toralImage η⁻¹))).IsMaximal →
    ∃ᶠ q in atTop, ∀ n : Ideal (R q), ∀ [_hn : n.IsMaximal],
      n.comap (heckeCenterMap q P.center) = RingHom.ker (P.eval (toralImage η⁻¹)) →
        d.vanishesAtIdeal q n

theorem geometricVanishing.characters (h : d.geometricVanishing P) :
    d.characterVanishing P := fun η _ reg => h (torusParameter η⁻¹) reg

set_option maxHeartbeats 2300000 in
theorem separates_of_characters [Nonempty I] (F : Type) [Field F] [Finite F]
    [Algebra F k] [Algebra.IsAlgebraic F k] (tk : (t:k) ≠ 0)
    (van : d.characterVanishing P) : S.separatesDistinct := by
  intro m χ lc dist
  apply Eventually.frequently
  filter_upwards with q
  intro x V _ _ σ sm _ y A eq fix
  subst χ
  let η := normalized 1 (inverseHalf (Units.mk0 (t:k) tk)) A.χ
  obtain ⟨gen,reg,fin,lift⟩ := P.lift F tk sm A m dist
  obtain ⟨j,h,le⟩ := ((van η gen reg fin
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
