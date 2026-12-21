import ACSP.HamiltonPrime

/-!
# Separating opposite torsion points

A translation and an isomorphism of fibers preserve vanishing. This
lets us use the actual evaluations at zero after translation, without
choosing a trivialization at either of the two torsion points.
-/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian NumberField IsDedekindDomain
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section

variable {F : Type} [Field F] [NumberField F] (v : OddPlace F)

def OddPlace.fraction : FieldAt v := (v.p : FieldAt v)⁻¹

theorem OddPlace.nonintegral : v.fraction ∉ ringAt v := by
  intro h
  have a : ‖(v.p : FieldAt v)⁻¹‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.mpr h
  have nz : (v.p : FieldAt v) ≠ 0 := Nat.cast_ne_zero.mpr v.prime.ne_zero
  have b := lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg (v.p : FieldAt v)) a) v.decay
  rw [← norm_mul,mul_inv_cancel₀ nz,norm_one] at b
  exact lt_irrefl _ b

theorem OddPlace.distinct {X : Type} [AddCommGroup X] (point : FieldAt v →+ X)
    (ker : ∀ x, point x = 0 → x ∈ ringAt v) :
    point v.fraction ≠ point (-v.fraction) := by
  intro e
  have h := ker (v.fraction - -v.fraction) (by rw [map_sub,e,sub_self])
  rw [sub_neg_eq_add,← two_mul] at h
  have hh : (2 : FieldAt v)⁻¹ ∈ ringAt v := half v.val v.property
  have hm := (ringAt v).mul_mem hh h
  rw [inv_mul_cancel_left₀ two_ne_zero] at hm
  exact v.nonintegral hm

variable {k U Y X : Type} [Field k] [AddCommGroup U] [Module k U] [AddCommGroup Y] [Module k Y]
    [AddCommGroup X]

structure Sections (v : OddPlace F) (X Y U : Type) [AddCommGroup X] [AddCommGroup Y]
    [Module k Y] [AddCommGroup U] [Module k U] where
  point : FieldAt v →+ X
  kernel : ∀ x, point x = 0 → x ∈ ringAt v
  vanishing : X → Submodule k Y
  separate : ∀ x y, x ≠ y → ¬ vanishing y ≤ vanishing x
  inc : Y →ₗ[k] U
  zero : U →ₗ[k] k
  shift : FieldAt v → U ≃ₗ[k] U
  translated : ∀ x, x = v.fraction ∨ x = -v.fraction → ∀ y, zero (shift x (inc y)) = 0 ↔ y ∈ vanishing (point x)

namespace Sections
variable {v} (D : Sections (k := k) v X Y U)

def eval (a : FieldAt v) : Y →ₗ[k] k :=
  D.zero.comp ((D.shift a).toLinearMap.comp D.inc)

theorem opposite : ¬ (D.eval (-v.fraction)).ker ≤ (D.eval v.fraction).ker := by
  intro h
  apply D.separate _ _ (v.distinct D.point D.kernel)
  intro y hy
  apply (D.translated _ (.inl rfl) _).mp
  exact h (show y ∈ (D.eval (-v.fraction)).ker from (D.translated _ (.inr rfl) _).mpr hy)

end Sections
end
end ACSP.Arithmetic.HamiltonSplit
