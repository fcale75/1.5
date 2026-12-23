import ACSP.HurwitzSampleAction

/-! # Checking equivariance on integral shears and the full exchange -/
namespace ACSP.Hurwitz.LocalModel
open Sp Sp.Parameter Picard Picard.Sim Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "P" => ℚ_[p]
local notation "O" => PadicInt.subring p
variable {k V U : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]
    (ρ : GroupSp (Fin 3) (ZMod p) →* V ≃ₗ[k] V)
    (τ : GroupSp (Fin 3) (ZMod p) →* U ≃ₗ[k] U) (b : V →ₗ[k] U)
local notation "M" => Matrix (Fin 3) (Fin 3) ℤ_[p]
local notation "J" => GroupSp (Fin 3) (ZMod p)

def compatible : Subgroup J where
  carrier := {g | ∀ v, b (ρ g v) = τ g (b v)}
  one_mem' := by intro v; rw [map_one,map_one]; rfl
  mul_mem' := by
    intro g h a d v
    rw [map_mul,map_mul,LinearEquiv.mul_apply,LinearEquiv.mul_apply,a _,d _]
  inv_mem' := by
    intro g a v
    apply (τ g).injective
    rw [← a _,← LinearEquiv.mul_apply,← LinearEquiv.mul_apply,← map_mul,← map_mul,
      mul_inv_cancel,map_one,map_one]
    rfl

theorem level_generate (H : Subgroup J)
    (up : ∀ B : M, ∀ h : B.IsSymm, reducedShear B h ∈ H)
    (sw : Sp.swap (Fin 3) 1 ∈ H) : H = ⊤ := by
  have all (B : Matrix (Fin 3) (Fin 3) (ZMod p)) (h : B.IsSymm) : upper B h ∈ H := by
    let f : ZMod p → ℤ_[p] := fun x => x.val
    have e : (B.map f).map PadicInt.toZMod = B := by
      ext i j
      simp [f]
    have u := up _ (h.map f)
    have eq : reducedShear _ (h.map f) = upper B h :=
      Subtype.ext (congrArg (fun X => fromBlocks 1 X 0 1) e)
    rwa [eq] at u
  apply one_lower all (one_ne_zero (α := ZMod p))
  let t := topScalar (Fin 3) (-(1:ZMod p)⁻¹)
  have ht : t ∈ H := all _ _
  have z := H.mul_mem (H.inv_mem ht) (H.mul_mem sw (H.inv_mem ht))
  change t⁻¹ * (t * bottomScalar (Fin 3) 1 * t * t⁻¹) ∈ H at z
  rwa [mul_inv_cancel_right,inv_mul_cancel_left] at z

theorem on_generators
    (up : ∀ B : M, ∀ h : B.IsSymm, ∀ v, b (ρ (reducedShear B h) v) =
      τ (reducedShear B h) (b v))
    (sw : ∀ v, b (ρ (Sp.swap (Fin 3) 1) v) = τ (Sp.swap (Fin 3) 1) (b v))
    (g : J) (v : V) : b (ρ g v) = τ g (b v) := by
  have e : compatible ρ τ b = ⊤ := level_generate _ up sw
  have h : g ∈ compatible ρ τ b := by rw [e]; trivial
  exact h v

end
end ACSP.Hurwitz.LocalModel
