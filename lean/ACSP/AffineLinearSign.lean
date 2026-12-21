import ACSP.PlaneAffineAction
import ACSP.SignFromInvariance

/-! # The upper bound from Theorem B forces the linear part to be a sign -/
namespace ACSP.Arithmetic.Dihedral
open Levels Inversion
noncomputable section
variable {k R M Z : Type} [Field k] [Group R] [AddCommGroup M] [Module k M]
    [AddCommGroup Z] [Module k Z] {D : Evaluation k M Z}

open Kernel
variable {C : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]

theorem square_of_bound (bound : Nat.card (Ab C) ∣ 2) (f : C →* Aff k)
    (lc : IsLocallyConstant f) (x : C) : lin (f x) ^ 2 = 1 := by
  let χ : C →* kˣ := SemidirectProduct.rightHom.comp f
  have eq : q C (x*x) = q C 1 := by
    rw [map_one,map_mul]
    rcases (Nat.dvd_prime Nat.prime_two).mp bound with h | h
    · exact (Nat.card_eq_one_iff_unique.mp h).1.elim
        (Additive.ofMul (q C x * q C x)) (0 : Ab C)
    exact killed_by_two h (Additive.ofMul (q C x))
  have e := same_character χ (lc.comp (fun z : Aff k => z.right)) eq
  rw [map_mul,map_one] at e
  rw [sq]
  exact congrArg Units.val e

theorem affine_sign (bound : Nat.card (Ab C) ∣ 2) (f : C →* Aff k)
    (lc : IsLocallyConstant f) :
    ∃ κ : C →* ℤˣ, IsLocallyConstant κ ∧
      (∀ x t, κ x • t = lin (f x) * t) ∧ ∀ x, lin (f x) ≠ 1 → κ x = -1 := by
  classical
  let ε (a : k) : ℤˣ := if a = 1 then 1 else -1
  have cases (x : C) := sq_eq_one_iff.mp (square_of_bound bound f lc x)
  have mul (x y : C) : ε (lin (f (x*y))) = ε (lin (f x)) * ε (lin (f y)) := by
    rw [map_mul,lin_mul]
    rcases cases x with h | h <;> rcases cases y with j | j <;>
      rw [h,j] <;> simp [ε]
    split <;> simp
  refine ⟨MonoidHom.mk' (fun x => ε (lin (f x))) mul,lc.comp (ε ∘ lin),?_,?_⟩
  · intro x t
    change ε (lin (f x)) • t = _
    rcases cases x with h | h
    · simp [h,ε]
    by_cases e : (-1 : k) = 1
    · simp [h,e,ε]
    simp [h,ε,e,Units.smul_def]
  exact fun x h => ite_eq_right h

end
end ACSP.Arithmetic.Dihedral
