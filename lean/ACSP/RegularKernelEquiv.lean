import ACSP.RegularChangeOfGroup
import ACSP.LinearGroupLattice

/-! # Algebraic isomorphisms preserve the congruence kernel -/
namespace ACSP.Arithmetic.Principal
open Module Kernel
noncomputable section
variable {F G H I W V T Γ Δ : Type} [Field F] [NumberField F] [Group G] [Group H]
    [Group Γ] [Group Δ] [AddCommGroup W] [Module F W] [AddCommGroup V] [Module F V]
    [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]
    {i : Γ →* G} {A : Γ →* Module.End ℤ (T → ℤ)}
    {j : Δ →* H} {B : Δ →* Module.End ℤ (I → ℤ)}
    (ρ : G → W ≃+ W) (σ : H → V ≃+ V) (α : G ≃* H)

omit [Fintype I] in
theorem entries_comp (c : V ≃+ (I → ℚ)) (x : G) :
    actionEntries (σ ∘ α) c x = actionEntries σ c (α x) := by
  funext a
  unfold actionEntries actionInBasis
  cases a with
  | mk u p => cases u <;> simp

omit [Fintype I] in
theorem modelsAction.comp {Y : IntegralModel j B} (hy : modelsAction σ Y) :
    modelsAction (σ ∘ α) (Y.transport α) := by
  obtain ⟨U,ft,dec,c,⟨P,hP⟩,⟨Q,hQ⟩⟩ := hy
  refine ⟨U,ft,dec,c,⟨P,fun x a => ?_⟩,⟨Q,fun x a => ?_⟩⟩
  · rw [entries_comp]
    exact hP _ _
  rw [entries_comp]
  exact hQ _ _

variable [FiniteDimensional F W] [FiniteDimensional F V]

theorem regular_kernel (eq : coefficients F ρ = coefficients F (σ ∘ α))
    {X : IntegralModel i A} {Y : IntegralModel j B}
    (hx : modelsAction ρ X) (hy : modelsAction σ Y) :
    Nonempty ((projection A).ker ≃ₜ* (projection B).ker) := by
  obtain ⟨U,ft,dec,b,hb,kb⟩ := hx
  obtain ⟨U',ft',dec',c,hc,kc⟩ := hy.comp σ α
  exact X.kernel_equiv (Y.transport α)
    (kb.trans ((regular_change ρ b (σ ∘ α) c eq.ge).trans hc))
    (kc.trans ((regular_change (σ ∘ α) c ρ b eq.le).trans hb))

theorem regular_order_two (eq : coefficients F ρ = coefficients F (σ ∘ α))
    {X : IntegralModel i A} {Y : IntegralModel j B}
    (hx : modelsAction ρ X) (hy : modelsAction σ Y)
    (h : Nonempty (Ab (projection B).ker ≃ₜ+ ZMod 2)) :
    Nonempty (Ab (projection A).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (projection A).ker) := by
  let e := (abEquiv (regular_kernel ρ σ α eq hx hy).some).trans h.some
  exact ⟨⟨e⟩,Finite.of_injective e e.injective⟩

end
end ACSP.Arithmetic.Principal
