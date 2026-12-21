import ACSP.IntegralHom
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Module.Rat

/-!
# Passing from rational endomorphisms to automorphisms

The integral endomorphisms span the rational algebra. The local
criterion gives a homomorphism into units of the integral ring
for any subgroup preserving every local lattice.
-/
namespace ACSP.Inversion.Integrality
noncomputable section

theorem denominator {W : Type} [AddCommGroup W] [Module ℚ W] (H : AddSubgroup W)
    (full : Submodule.span ℚ (H : Set W) = ⊤) (x : W) :
    ∃ n : ℕ, n ≠ 0 ∧ n • x ∈ H := by
  have hx : x ∈ Submodule.span ℚ (H : Set W) := by rw [full]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y h => exact ⟨1,one_ne_zero,by simpa using h⟩
  | zero => exact ⟨1,one_ne_zero,by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨n,hn,ey⟩ := hy
    obtain ⟨m,hm,ez⟩ := hz
    refine ⟨n*m,mul_ne_zero hn hm,?_⟩
    rw [smul_add, mul_smul, mul_smul, smul_comm n m y]
    exact H.add_mem (H.nsmul_mem ey _) (H.nsmul_mem ez _)
  | smul q y _ hy =>
    obtain ⟨n,hn,ey⟩ := hy
    refine ⟨q.den * n, mul_ne_zero q.den_pos.ne' hn, ?_⟩
    rw [mul_smul, smul_comm n q, ← Nat.cast_smul_eq_nsmul ℚ, ← mul_smul,
      Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]
    exact H.zsmul_mem ey _

variable {B Γ : Type} [Ring B] [Module ℚ B] [Group Γ]

structure Order (B : Type) [Ring B] [Module ℚ B] where
  O : Subring B
  full : Submodule.span ℚ (O : Set B) = ⊤
  localAt : ℕ → AddSubgroup B
  cancel : ∀ p : ℕ, p.Prime → Cancels O.toAddSubgroup (localAt p) p

namespace Order
variable (S : Order B) (ρ : Γ →* B)
    (level : ∀ (g : Γ) (p : ℕ), p.Prime → ρ g ∈ S.localAt p)

include level in
theorem integral (g : Γ) : ρ g ∈ S.O :=
  global S.localAt S.cancel _ (denominator _ S.full _) (level g)

def integralAction (level : ∀ (g : Γ) (p : ℕ), p.Prime → ρ g ∈ S.localAt p) :
    Γ →* S.O where
  toFun g := ⟨ρ g,S.integral ρ level g⟩
  map_one' := Subtype.ext (map_one ρ)
  map_mul' x y := Subtype.ext (map_mul ρ x y)

def automorphisms (level : ∀ (g : Γ) (p : ℕ), p.Prime → ρ g ∈ S.localAt p) :
    Γ →* S.Oˣ := (S.integralAction ρ level).toHomUnits

theorem apply (g : Γ) : (S.automorphisms ρ level g).val.val = ρ g := rfl

theorem faithful (inj : Function.Injective ρ) :
    Function.Injective (S.automorphisms ρ level) := fun _ _ h =>
  inj (congrArg (fun u : S.Oˣ => u.val.val) h)

end Order
end
end ACSP.Inversion.Integrality
