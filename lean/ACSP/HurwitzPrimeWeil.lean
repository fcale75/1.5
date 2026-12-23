import ACSP.HurwitzLeviFormula

/-! # Existence of the finite models over an algebraically closed field -/

namespace ACSP.Hurwitz.FiniteModel.Construction
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F


local notation "W₃" => Vec (Fin 3) F

local notation "Ops" => Functions F k ≃ₗ[k] Functions F k
variable (ψ : F → kˣ) (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (nt : ∃ a, ψ a ≠ 1)

variable (k) [CharP k 2] [IsAlgClosed k]

theorem model_exists (p : ℕ) [Fact p.Prime] (odd : Odd p) :
    Nonempty (Formulas (ZMod p) k) := by
  have nz : (p:k) ≠ 0 := by
    obtain ⟨n,e⟩ := odd
    rw [e,Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero k 2,zero_mul,zero_add,Nat.cast_one]
    exact one_ne_zero
  obtain ⟨χ,inj⟩ := Picard.faithful_residue p nz
  let ψ : ZMod p → kˣ := fun a => (χ a).toMul
  have add (a b : ZMod p) : ψ (a+b) = ψ a * ψ b :=
    congrArg Additive.toMul (map_add χ a b)
  have nt : ∃ a, ψ a ≠ 1 := by
    refine ⟨1,fun e => one_ne_zero (inj ?_)⟩
    rw [map_zero]
    exact Additive.toMul.injective e
  have two : (2 : ZMod p) ≠ 0 := by
    intro z
    have lt : 2 < p := by
      have ge := (Fact.out : p.Prime).two_le
      obtain ⟨n,e⟩ := odd
      omega
    have h : ((2:ℕ) : ZMod p) = 0 := by simpa using z
    have e := ZMod.val_natCast_of_lt lt
    rw [h,ZMod.val_zero] at e
    contradiction
  exact ⟨model ψ add nt (by rw [ZMod.card]; exact odd) two⟩

def atPrimeThree : Formulas (ZMod 3) k := (model_exists k 3 ⟨1,rfl⟩).some
def atPrimeFive : Formulas (ZMod 5) k := (model_exists k 5 ⟨2,rfl⟩).some

end
end ACSP.Hurwitz.FiniteModel.Construction
