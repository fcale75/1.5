import ACSP.WhittakerExponent

/-! # For every smooth Kirillov model the epsilon exponent is the least K₁ level -/
namespace ACSP.ClassSet.Kirillov
open Matrix IsUltrametricDist
noncomputable section
variable {P : Type} [NormedField P]
local notation "G" => GL (Fin 2) P

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {τ : GL (Fin 2) P →* Y ≃ₗ[ℂ] Y} {p : Pˣ}

open Picard

theorem conductor_unique {a b : ℕ} (h : newvectorConductor τ a)
    (k : newvectorConductor τ b) : a = b := by
  obtain ⟨u,_,hu,gu,la⟩ := h
  obtain ⟨v,_,hv,gv,lb⟩ := k
  have e := le_antisymm (gv _ hu) (gu _ hv)
  rw [e] at la
  exact la.unique lb

namespace Model
variable (M : Model τ p)
    [IsUltrametricDist P] [ProperSpace P] [Nontrivial Y]

theorem unique_exponent (sm : Smooth τ) : ∃! m, M.exponent m := by
  obtain ⟨m,h⟩ := M.zeta_exists sm
  exact ⟨m,h.exponent sm,fun _ g => conductor_unique (M.newvector sm g.zeta) (M.newvector sm h)⟩

theorem exponent_iff_level (sm : Smooth τ) (a : ℕ) :
    M.exponent a ↔ newvectorConductor τ a := by
  refine ⟨fun h => M.newvector sm h.zeta,fun level => ?_⟩
  obtain ⟨m,h⟩ := M.zeta_exists sm
  rw [conductor_unique level (M.newvector sm h)]
  exact h.exponent sm

end Model
end
end ACSP.ClassSet.Kirillov
