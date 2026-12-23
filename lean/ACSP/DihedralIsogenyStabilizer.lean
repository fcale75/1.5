import ACSP.DihedralIsogenyLevel

/-! # The common level is the stabilizer of the kernel of the isogeny

For the converse it suffices that the action of the order modulo p on
the p-torsion of one factor be faithful.
-/
namespace ACSP.Hermitian.Orders
open Module Submodule
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D]

open Form.UnitPair.Frame NumberField IsDedekindDomain
variable {r : ℕ}
namespace AuxiliaryOrder
variable (A : AuxiliaryOrder D r)
open Matrix
open scoped Matrix.Module
variable {V : Type} [AddCommGroup V] [Module Dᵐᵒᵖ V]
    {H : Form Dᵐᵒᵖ V} {P : H.UnitPair} {m : ℕ} (F : P.Frame m)
local notation "J" => Fin 3 ⊕ Fin m
local notation "ι" => inclusion A.S

variable {T : Type} [AddCommGroup T] [Module A.S T]

theorem detect_matrix (detect : ∀ a : A.S, (∀ x : T, a • x = 0) → ∃ y : A.S, a = A.p • y)
    (M : Matrix (J) (J) A.S) (zero : ∀ t : (J) → T, M • t = 0) :
    ∃ N, M = A.p • N := by
  have step (i j : J) : ∃ y : A.S, M i j = A.p • y := by
    apply detect
    intro x
    have h := congrFun (zero (Pi.single j x)) i
    simpa [Matrix.Module.smul_apply,Pi.single_apply,smul_ite] using h
  choose N h using step
  exact ⟨Matrix.of N,Matrix.ext h⟩

variable [CharZero D]

theorem stabilizes_iff (kill : ∀ t : T, A.p • t = 0)
    (detect : ∀ a : A.S, (∀ x : T, a • x = 0) → ∃ y : A.S, a = A.p • y)
    (g : F.levelTwo (ι)) :
    g ∈ A.common F ↔ ∀ x : (J) → T, A.b • x = 0 →
      A.b • F.productAction (ι) T g x = 0 := by
  constructor
  · intro h x hx
    have e := A.commute_points F ⟨g,h⟩ x
    rw [hx,map_zero] at e
    exact e.symm
  intro h
  rw [A.common_mod_prime]
  apply A.detect_matrix detect
  intro t
  rw [mul_smul,mul_smul,Matrix.Module.scalar_smul,Matrix.Module.scalar_smul,
    ← product_action]
  apply h
  rw [← mul_smul,A.norm_right,Nat.cast_smul_eq_nsmul]
  exact funext fun i => kill (t i)

end AuxiliaryOrder
end
end ACSP.Hermitian.Orders
