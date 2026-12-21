import ACSP.BallTranslation
import ACSP.ConnectedSurface

/-!
# The comparison with the lattice at the base point

The rational group acts on the cosets away from t and through τ at t.
Only the stabilizer of the base point and the cosets of the rational
representatives are needed. The map on cohomology and its translation
law are consequences.
-/
namespace ACSP.Picard.Sim.Ball
noncomputable section
variable {Γ I : Type} [Group Γ] {t : ℕ} [Fact t.Prime] {τ : Γ →* GroupAt ℚ_[t] I}
    {X k : Type} [MulAction Γ X] [Field k] {q : ℕ}
local notation "G" => GroupAt ℚ_[t] I

variable {R A B : Type} [Group R] [Group A] [TopologicalSpace A] [Group B]
    {d : R →* A} {U : OpenSubgroup A} {f : R →* B} {L : Subgroup B}
    {ι : J t I q →* A}

structure Orbit (d : R →* A) (U : OpenSubgroup A) (f : R →* B)
    (L : Subgroup B) (ι : J t I q →* A) where
  Γ : Subgroup B
  X : Type
  [away : MulAction Γ X]
  τ : Γ →* G
  x : X
  le : L ≤ Γ
  stab : ∀ γ : Γ, γ.val ∈ L ↔ γ • x = x ∧ τ γ ∈ fullLevel t I q
  representative : ∀ h γ, (ι h)⁻¹ * d γ ∈ U → ∃ r : Γ, r.val = f γ ∧
    r • x = x ∧ (inclusion t I q h)⁻¹ * τ r ∈ fullLevel t I q

attribute [instance] Orbit.away

theorem decompose {C V W Z : Type} [AddCommMonoid C] [Module k C]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z]
    (p : C →ₗ[k] V) (r : C →ₗ[k] Z) (e : W ≃ₗ[k] Z)
    (hp : Function.Surjective p) (hr : Function.Surjective r)
    (kill : ∀ c, p c = 0 → r c = 0) :
    ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module k Y) (s : V ≃ₗ[k] W × Y),
      ∀ c, e (s (p c)).1 = r c := by
  obtain ⟨f,hf⟩ := descend p r hp kill
  have onto : Function.Surjective f := by
    intro z
    obtain ⟨c,hc⟩ := hr z
    exact ⟨p c,(hf c).trans hc⟩
  let g := e.symm.toLinearMap.comp f
  obtain ⟨s,hs⟩ := split_map g (e.symm.surjective.comp onto)
  refine ⟨↥g.ker,inferInstance,inferInstance,s,fun c => ?_⟩
  rw [hs]
  change e (e.symm (f (p c))) = _
  rw [LinearEquiv.apply_symm_apply,hf]

theorem compare_cycles {C V : Type} [AddCommMonoid C] [Module k C] [AddCommGroup V] [Module k V]
    {ρ : G →* V ≃ₗ[k] V}
    (p : C →ₗ[k] fullFixed q ρ) (r : C →ₗ[k] (Additive L →+ k))
    (hp : Function.Surjective p) (hr : Function.Surjective r)
    (kill : ∀ c, p c = 0 → r c = 0) (T : J t I q → C → C)
    (tr : ∀ h c, p (T h c) = ⟨act q ρ h (p c).val,full_stable q ρ h _ (p c).property⟩)
    (ev : ∀ h c γ, (ι h)⁻¹ * d γ ∈ U → ∀ x y : L, y.val = (f γ)⁻¹ * x.val * f γ →
      r c (.ofMul y) = r (T h c) (.ofMul x)) :
    ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module k Y),
      Nonempty (Comparison d U f L ι ρ Y) := by
  obtain ⟨Y,_,_,e,formula⟩ := decompose (C := C) (k := k)
    (V := ↥(fullFixed q ρ)) (Z := Additive L →+ k) (W := first L k)
    p r (value L k) hp hr kill
  refine ⟨Y,inferInstance,inferInstance,⟨⟨e,?_⟩⟩⟩
  intro h v γ hγ x y eq
  obtain ⟨c,rfl⟩ := hp v
  rw [← tr h c,formula,formula]
  exact ev h c γ hγ x y eq

namespace Orbit
variable (D : Orbit d U f L ι)

def point : BasePoint D.τ D.X L q where
  x := D.x
  u := Subgroup.inclusion D.le
  inj := Subgroup.inclusion_injective _
  stab γ := by
    rw [← D.stab]
    exact ⟨fun ⟨l,hl⟩ => hl ▸ l.property,fun h => ⟨⟨γ.val,h⟩,rfl⟩⟩

theorem comparison [Finite I] (tk : (t:k) ≠ 0) (M : Model D.τ D.X k) :
    ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module k Y),
      Nonempty (Comparison d U f L ι M.ρ Y) := by
  let b := D.point
  refine compare_cycles (C := ↥(atLevel D.τ D.X k q)) (k := k) (V := M.V) (ρ := M.ρ)
    (toClass M q) (b.evaluate k) (onto_class M tk q) (b.onto_evaluate (k := k))
    (b.evaluate_zero M tk) translateLevel (translate_class M) ?_
  intro h c γ hγ x y eq
  obtain ⟨a,ha,away,here⟩ := D.representative h γ hγ
  have conj : b.u x * a = a * b.u y := by
    apply Subtype.ext
    change x.val * a.val = a.val * y.val
    rw [ha,eq,← mul_assoc,mul_inv_cancel_left]
  exact b.translation c h a away here x y conj

end Orbit

end
end ACSP.Picard.Sim.Ball

