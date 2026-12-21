import ACSP.HilbertCompatibility

/-! # Recovering inertia and Frobenius from a Weil–Deligne isomorphism

The monodromy operator on the Galois side is in the original basis.
Change basis only after removing the exponential. Keep the unipotent
part of Frobenius, which need not be the identity. -/
namespace ACSP.LocalInertia
open Matrix
noncomputable section
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
local notation "G" => GL (Fin 2) ℂ

def transportWD (u : G) : M →ₐ[ℂ] M where
  toFun x := u.val * x * (u⁻¹).val
  map_add' := by intros; simp [mul_add,add_mul]
  map_zero' := by simp
  map_one' := by simp
  map_mul' := by
    intro x y
    have cancel : (u⁻¹).val * (u.val * (y * (u⁻¹).val)) = y * (u⁻¹).val := by
      rw [← Matrix.mul_assoc,Units.inv_mul,one_mul]
    simp only [Matrix.mul_assoc,cancel]
  commutes' := by
    intro r
    rw [Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,Matrix.mul_one,
      Matrix.smul_mul,Units.mul_inv]

theorem transportWD.undo (u : G) (x : M) :
    transportWD u (transportWD u⁻¹ x) = x := by
  change u.val * ((u⁻¹).val * x * ((u⁻¹)⁻¹).val) * (u⁻¹).val = _
  rw [inv_inv,← Matrix.mul_assoc,← Matrix.mul_assoc,Units.mul_inv,
    Matrix.one_mul,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]

theorem transportWD.inertia (u : G) (X A N : M) (t : ℂ)
    (sq : N ^ 2 = 0) (eq : X * (1 - t • transportWD u N) = transportWD u A) :
    X = u.val * (A * (1 + t • N)) * (u⁻¹).val := by
  have cancel : (1 - t • N) * (1 + t • N) = 1 := by
    rw [sub_mul,one_mul,mul_add,mul_one,← pow_two,smul_pow,sq,smul_zero,add_zero,
      add_sub_cancel_right]
  change X = transportWD u (A * (1 + t • N))
  rw [_root_.map_mul,← eq,← _root_.map_smul (transportWD u),← _root_.map_one (transportWD u),
    ← map_sub,Matrix.mul_assoc,← _root_.map_mul,map_one,cancel,map_one,mul_one]

theorem transportWD.frobenius (u : G) (X A B : M) (s : ℂ) (nz : s ≠ 0)
    (nil : IsNilpotent (B - 1)) (comm : Commute (transportWD u (s • A)) B)
    (eq : X = transportWD u (s • A) * B) :
    ∃ U : M, IsNilpotent U ∧ Commute A U ∧
      X = u.val * ((s • A) * (1 + U)) * (u⁻¹).val := by
  let U := transportWD u⁻¹ (B - 1)
  have un : transportWD u U = B - 1 := undo u _
  have inj : Function.Injective (transportWD u) :=
    Function.LeftInverse.injective (g := transportWD u⁻¹) (fun x => by
      simpa using undo u⁻¹ x)
  refine ⟨U,nil.map _,?_,?_⟩
  · have h : Commute (s • A) U := by
      apply inj
      rw [_root_.map_mul,_root_.map_mul,un]
      exact (comm.sub_right (Commute.one_right _)).eq
    have k := h.smul_left s⁻¹
    rwa [inv_smul_smul₀ nz] at k
  change X = transportWD u ((s • A) * (1 + U))
  rw [_root_.map_mul,map_add,map_one,un,add_sub_cancel,eq]

end
end ACSP.LocalInertia
