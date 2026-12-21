import ACSP.RationalActionCoordinates

/-! # A basis independent conclusion on the congruence kernel

An integral model is compared with the defining rational representation
in any one rational basis. Changing that basis gives the same test. -/
namespace ACSP.Arithmetic.Principal
noncomputable section
open Kernel

variable {G W Γ T : Type} [Group G] [AddCommGroup W] [Group Γ]
    [DecidableEq T] {i : Γ →* G} {A : Γ →* Module.End ℤ (T → ℤ)}
    (ρ : G → W ≃+ W) (X : IntegralModel i A)

def modelsAction : Prop :=
  ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (b : W ≃+ (S → ℚ)),
    expressedBy (actionEntries ρ b) X.coords ∧ expressedBy X.coords (actionEntries ρ b)

def ActionOrderTwo : Prop :=
  ∀ {Δ S : Type} [Group Δ] [Fintype S] [DecidableEq S]
    {j : Δ →* G} {B : Δ →* Module.End ℤ (S → ℤ)} (Y : IntegralModel j B),
    modelsAction ρ Y →
      Nonempty (Ab (projection B).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (projection B).ker)

def ActionInfinite : Prop :=
  ∀ {Δ S : Type} [Group Δ] [Fintype S] [DecidableEq S]
    {j : Δ →* G} {B : Δ →* Module.End ℤ (S → ℤ)} (Y : IntegralModel j B),
    modelsAction ρ Y → Infinite (Ab (projection B).ker) ∧ Infinite (projection B).ker

variable {ρ X}

theorem modelsAction.compare {Δ S : Type} [Group Δ] [DecidableEq S]
    {j : Δ →* G} {B : Δ →* Module.End ℤ (S → ℤ)} {Y : IntegralModel j B}
    (h : modelsAction ρ X) (k : modelsAction ρ Y) : polynomialIn X Y := by
  obtain ⟨T',ft,dt,b,_,u⟩ := h
  obtain ⟨S',fs,ds,c,v,_⟩ := k
  exact u.trans ((action_change ρ b c).trans v)

theorem modelsAction.of_entries [Fintype T] (b : W ≃+ (T → ℚ)) (eq : X.coords = actionEntries ρ b) :
    modelsAction ρ X := by
  refine ⟨T,inferInstance,inferInstance,b,?_⟩
  rw [eq]
  exact ⟨action_change ρ b b,action_change ρ b b⟩

theorem modelsAction.order_two (h : modelsAction ρ X) (proof : ModelOrderTwo X) :
    ActionOrderTwo ρ := by
  intro Δ S _ _ _ j B Y k
  exact proof Y (h.compare k) (k.compare h)

theorem modelsAction.infinite (h : modelsAction ρ X) (proof : ModelInfinite X) :
    ActionInfinite ρ := by
  intro Δ S _ _ _ j B Y k
  exact proof Y (h.compare k) (k.compare h)

end
end ACSP.Arithmetic.Principal
