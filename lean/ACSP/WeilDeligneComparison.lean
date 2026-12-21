import ACSP.WeilDeligneMatrices

/-! # What local compatibility gives on inertia and geometric Frobenius

In dimension two the exponential factor is 1 + tN. On inertia N
commutes with the finite part. Its contribution to the trace is zero
even without using the vanishing of the tame character on wild inertia. -/
namespace ACSP.LocalInertia
open Matrix
noncomputable section
variable {k Γ : Type} [Field k] [Group Γ] (e : k ≃+* ℂ)
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
local notation "G" => GL (Fin 2) ℂ

def InertiaFormula (ρ : Γ →* GL (Fin 2) k) (τ : Γ →* G) (N : M) : Prop :=
  N ^ 2 = 0 ∧ (∀ g, Commute (τ g).val N) ∧
    ∃ (c : G) (t : Γ → ℂ), ∀ g,
      e.toRingHom.mapMatrix (ρ g).val = c.val * ((τ g).val * (1 + t g • N)) * (c⁻¹).val

def FrobeniusFormula (g : GL (Fin 2) k) (s : G) : Prop :=
  ∃ (c : G) (U : M), IsNilpotent U ∧ Commute s.val U ∧
    e.toRingHom.mapMatrix g.val = c.val * (s.val * (1 + U)) * (c⁻¹).val

variable {e} {ρ : Γ →* GL (Fin 2) k} {τ : Γ →* G} {N : M}

theorem InertiaFormula.trace (h : InertiaFormula e ρ τ N) (g : Γ) :
    (τ g).val.trace = e (ρ g).val.trace := by
  obtain ⟨nil,comm,c,t,eq⟩ := h
  have sq : IsNilpotent (t g • N) := ⟨2,by rw [smul_pow,nil,smul_zero]⟩
  have m : e (ρ g).val.trace = (e.toRingHom.mapMatrix (ρ g).val).trace := by
    rw [Matrix.trace,map_sum]
    rfl
  rw [m,eq,trace_units_conj,commute_unipotent_trace ((comm g).smul_right _) sq]

theorem InertiaFormula.unramified (h : InertiaFormula e ρ 1 0) (g : Γ) :
    ρ g = 1 := by
  obtain ⟨_,_,c,t,eq⟩ := h
  specialize eq g
  rw [smul_zero,add_zero,MonoidHom.one_apply,Units.val_one,mul_one,mul_one,Units.mul_inv] at eq
  apply Units.ext
  rw [Units.val_one]
  apply Matrix.ext
  intro i j
  apply e.injective
  change e.toRingHom.mapMatrix (ρ g).val i j =
    e.toRingHom.mapMatrix (1 : Matrix (Fin 2) (Fin 2) k) i j
  rw [eq,map_one]

theorem FrobeniusFormula.polynomial {g : GL (Fin 2) k} {s : G}
    (h : FrobeniusFormula e g s) :
    g.val.charpoly.map e.toRingHom = s.val.charpoly := by
  obtain ⟨c,U,nil,comm,eq⟩ := h
  rw [← Matrix.charpoly_map]
  change (e.toRingHom.mapMatrix g.val).charpoly = _
  rw [eq,GeneralLinearGroup.coe_inv,charpoly_units_conj,commute_unipotent_polynomial comm nil]

end
end ACSP.LocalInertia
