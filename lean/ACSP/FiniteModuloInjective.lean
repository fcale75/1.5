import ACSP.FiniteModuloLift

namespace ACSP.Polarization.Finiteness
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]

theorem FiniteModulo.injective {Z B : Submodule k V} {f : V →ₗ[k] W}
    (h : FiniteModulo (Z.map f) (B.map f)) (inj : Function.Injective f) :
    FiniteModulo Z B := by
  have g : FiniteModulo ((B ⊔ Z).map f) (B.map f) := by
    rw [Submodule.map_sup]
    exact h.of_sup le_rfl
  have a := g.lift le_sup_left
  rw [LinearMap.ker_eq_bot.mpr inj,inf_bot_eq,sup_bot_eq] at a
  exact a.mono le_sup_right le_rfl

theorem FiniteModulo.bottom {Z : Submodule k V} (h : FiniteModulo Z ⊥) : Z.FG := by
  obtain ⟨S,s,le⟩ := h
  rw [sup_bot_eq] at le
  exact s.of_le le

theorem FiniteModulo.image {Z B : Submodule k V} (h : FiniteModulo Z B) (f : V →ₗ[k] W)
    (van : B ≤ LinearMap.ker f) : (Z.map f).FG :=
  ((h.map f).mono le_rfl (Submodule.map_le_iff_le_comap.mpr van)).bottom

end
end ACSP.Polarization.Finiteness
