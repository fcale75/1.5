import ACSP.QuotientVanishing
import ACSP.LimitInjection

/-! # Changing the symmetric space equivariantly at all levels -/
namespace ACSP.Picard.Sim.Ball
open Singular
noncomputable section
variable {Γ I : Type} [Group Γ] {t : ℕ} [Fact t.Prime]
    (τ : Γ →* GroupAt ℚ_[t] I) (X : Type) [MulAction Γ X]
    {D D' : Domain Γ} (e : D'.D ≃ₜ D.D) (act : ∀ (g : Γ) x, e (g • x) = g • e x)

def changeBase (q : ℕ) : C(Base τ X D'.D q, Base τ X D.D q) := by
  let f : Copies τ X D'.D q → Base τ X D.D q :=
    fun u => Quotient.mk (MulAction.orbitRel Γ _) (u.1,e u.2)
  have compat : ∀ x y, (MulAction.orbitRel Γ _) x y → f x = f y := by
    intro x y h
    obtain ⟨g,rfl⟩ := MulAction.orbitRel_apply.mp h
    exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g,Prod.ext rfl (act g y.2).symm⟩)
  exact ⟨Quotient.lift f compat,continuous_quot_lift compat
    (continuous_quotient_mk'.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)))⟩

include act in
theorem changeBase_inverse (q : ℕ) :
    ∃ f : C(Base τ X D.D q,Base τ X D'.D q),
      (changeBase τ X e act q).comp f = ContinuousMap.id _ := by
  have inv (g : Γ) (x : D.D) : e.symm (g • x) = g • e.symm x := by
    apply e.injective
    rw [e.apply_symm_apply,act,e.apply_symm_apply]
  refine ⟨changeBase τ X e.symm inv q,ContinuousMap.ext fun x => ?_⟩
  obtain ⟨u,rfl⟩ := Quotient.exists_rep x
  exact congrArg (fun y : D.D => Quotient.mk (MulAction.orbitRel Γ _) (u.1,y))
    (e.apply_symm_apply u.2)

include act in
theorem changeBase_commutes {n q : ℕ} {a : GroupAt ℚ_[t] I} (h : Admits n q a) :
    (changeBase τ X e act q).comp h.proj = h.proj.comp (changeBase τ X e act n) := by
  apply ContinuousMap.ext
  intro x
  obtain ⟨u,rfl⟩ := Quotient.exists_rep x
  rfl

variable (k : Type) [Field k]

include act in
theorem changeBase_injective (q : ℕ) :
    Function.Injective (pullback (changeBase τ X e act q) k) := by
  obtain ⟨f,hf⟩ := changeBase_inverse τ X e act q
  suffices Function.LeftInverse (pullback f k) (pullback (changeBase τ X e act q) k) from
    this.injective
  intro x
  obtain ⟨c,rfl⟩ := (Singular.boundary (Base τ X D.D q) k).range.mkQ_surjective x
  change pullback ((changeBase τ X e act q).comp f) k ((Singular.boundary (Base τ X D.D q) k).range.mkQ c) = _
  rw [hf]
  rfl

include act in
theorem changeBase_limit [Finite I] :
    ∃ F : (Copies.cohomology τ X D.D k).Limit →ₗ[k] (Copies.cohomology τ X D'.D k).Limit,
      Function.Injective F ∧ ∀ a x,
      F ((Copies.cohomology τ X D.D k).rep a x) = (Copies.cohomology τ X D'.D k).rep a (F x) := by
  apply limit_injection _ _ (fun q => pullback (changeBase τ X e act q) k)
    (changeBase_injective τ X e act k)
  intro n q a h x
  obtain ⟨c,rfl⟩ := (Singular.boundary (Base τ X D.D q) k).range.mkQ_surjective x
  let y := (Singular.boundary (Base τ X D.D q) k).range.mkQ c
  change pullback (h.proj.comp (changeBase τ X e act n)) k y =
    pullback ((changeBase τ X e act q).comp h.proj) k y
  rw [changeBase_commutes]

end
end ACSP.Picard.Sim.Ball
