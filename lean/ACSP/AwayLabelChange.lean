import ACSP.DomainQuotients

/-! # Changing the labels away from t in ordinary cohomology -/
namespace ACSP.Picard.Sim.Ball
open Singular
noncomputable section
variable {Γ I : Type} [Group Γ] {t : ℕ} [Fact t.Prime]
    (τ : Γ →* GroupAt ℚ_[t] I) {X Y : Type} [MulAction Γ X] [MulAction Γ Y]
    (D : Domain Γ) (e : Y ≃ X) (act : ∀ (g : Γ) y, e (g • y) = g • e y)

def changeAway (q : ℕ) : C(Base τ Y D.D q, Base τ X D.D q) := by
  let m : Labels τ Y q → Labels τ X q := fun z => ⟨e z.away,z.localCoset⟩
  let f : Copies τ Y D.D q → Base τ X D.D q :=
    fun z => Quotient.mk (MulAction.orbitRel Γ _) (m z.1,z.2)
  have compat : ∀ x y, (MulAction.orbitRel Γ _) x y → f x = f y := by
    intro x y h
    obtain ⟨g,rfl⟩ := MulAction.orbitRel_apply.mp h
    apply Quotient.sound
    refine MulAction.orbitRel_apply.mpr ⟨g,Prod.ext ?_ rfl⟩
    exact congrArg (fun a => (⟨a,τ g • y.1.localCoset⟩ : Labels τ X q)) (act g y.1.away).symm
  exact ⟨Quotient.lift f compat,continuous_quot_lift compat
    (continuous_quotient_mk'.comp
      (((continuous_of_discreteTopology (f := m)).comp continuous_fst).prodMk continuous_snd))⟩

include act in
theorem changeAway_inverse (q : ℕ) :
    ∃ f : C(Base τ X D.D q,Base τ Y D.D q),
      (changeAway τ D e act q).comp f = ContinuousMap.id _ := by
  have inv (g : Γ) (x : X) : e.symm (g • x) = g • e.symm x := by
    apply e.injective
    rw [e.apply_symm_apply,act,e.apply_symm_apply]
  refine ⟨changeAway τ D e.symm inv q,ContinuousMap.ext fun x => ?_⟩
  obtain ⟨z,g,d,rfl⟩ := Admits.every_base x
  exact congrArg (fun y => Quotient.mk (MulAction.orbitRel Γ _)
    (Labels.atPoint τ q y g,d)) (e.apply_symm_apply z)

include act in
theorem changeAway_commutes {n q : ℕ} {a : GroupAt ℚ_[t] I} (h : Admits n q a) :
    (changeAway τ D e act q).comp h.proj = h.proj.comp (changeAway τ D e act n) := by
  apply ContinuousMap.ext
  intro x
  obtain ⟨z,g,d,rfl⟩ := Admits.every_base x
  rfl

variable (k : Type) [Field k]

include act in
theorem changeAway_injective (q : ℕ) :
    Function.Injective (pullback (changeAway τ D e act q) k) := by
  obtain ⟨f,hf⟩ := changeAway_inverse τ D e act q
  suffices Function.LeftInverse (pullback f k) (pullback (changeAway τ D e act q) k) from
    this.injective
  intro x
  obtain ⟨c,rfl⟩ := (Singular.boundary (Base τ X D.D q) k).range.mkQ_surjective x
  change pullback ((changeAway τ D e act q).comp f) k
    ((Singular.boundary (Base τ X D.D q) k).range.mkQ c) = _
  rw [hf]
  rfl

include act in
theorem changeAway_limit [Finite I] :
    ∃ F : (Copies.cohomology τ X D.D k).Limit →ₗ[k] (Copies.cohomology τ Y D.D k).Limit,
      Function.Injective F ∧ ∀ a x,
      F ((Copies.cohomology τ X D.D k).rep a x) = (Copies.cohomology τ Y D.D k).rep a (F x) := by
  apply limit_injection _ _ (fun q => pullback (changeAway τ D e act q) k)
    (changeAway_injective τ D e act k)
  intro n q a h x
  obtain ⟨c,rfl⟩ := (Singular.boundary (Base τ X D.D q) k).range.mkQ_surjective x
  let y := (Singular.boundary (Base τ X D.D q) k).range.mkQ c
  change pullback (h.proj.comp (changeAway τ D e act n)) k y =
    pullback ((changeAway τ D e act q).comp h.proj) k y
  rw [changeAway_commutes]

end
end ACSP.Picard.Sim.Ball
