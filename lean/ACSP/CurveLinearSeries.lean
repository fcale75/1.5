import ACSP.SectionPoints
import Mathlib.LinearAlgebra.Projectivization.Basic

/-! # Separating two points using the morphism to projective space -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian NumberField Module
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : OddPlace F}
    {k U Y X : Type} [Field k] [AddCommGroup U] [Module k U] [AddCommGroup Y] [Module k Y]
    [AddCommGroup X]

/-- Evaluations in chosen bases of the fibers of the line bundle.
Changing the lift of a translation changes the evaluation by a unit. -/
structure LinearSeries (k Y U : Type) [Field k] [AddCommGroup Y] [Module k Y]
    [AddCommGroup U] [Module k U] (a : FieldAt v →+ X) where
  value : X → (Y →ₗ[k] k)
  free : ∀ x, value x ≠ 0
  embedding : Function.Injective (fun x => Projectivization.mk k (value x) (free x))
  inc : Y →ₗ[k] U
  zero : U →ₗ[k] k
  shift : FieldAt v → U ≃ₗ[k] U
  fiber : ∀ t, t = v.fraction ∨ t = -v.fraction → ∃ c : kˣ, ∀ y, zero (shift t (inc y)) = c.val * value (a t) y

variable {a : FieldAt v →+ X} (L : LinearSeries k Y U a)

theorem LinearSeries.separates (x y : X) (ne : x ≠ y) :
    ¬ (L.value y).ker ≤ (L.value x).ker := by
  intro le
  obtain ⟨z,hz⟩ : ∃ z, L.value y z ≠ 0 := by
    by_contra! bad
    exact L.free y (LinearMap.ext bad)
  apply ne
  apply L.embedding
  apply (Projectivization.mk_eq_mk_iff' k _ _ _ _).mpr
  refine ⟨L.value x z / L.value y z,LinearMap.ext fun w => ?_⟩
  have e : L.value y z • w - L.value y w • z ∈ (L.value y).ker := by
    rw [LinearMap.mem_ker,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
  have h := LinearMap.mem_ker.mp (le e)
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,sub_eq_zero] at h
  change L.value x z / L.value y z * L.value y w = L.value x w
  rw [div_mul_eq_mul_div,div_eq_iff hz,mul_comm,← h,mul_comm]

def LinearSeries.sections (ker : ∀ t, a t = 0 ↔ t ∈ ringAt v) : Sections (k := k) v X Y U where
  point := a
  kernel t := (ker t).mp
  vanishing x := (L.value x).ker
  separate := L.separates
  inc := L.inc
  zero := L.zero
  shift := L.shift
  translated t ht y := by
    obtain ⟨c,hc⟩ := L.fiber t ht
    rw [hc,mul_eq_zero,or_iff_right c.ne_zero,LinearMap.mem_ker]

end
end ACSP.Arithmetic.HamiltonSplit
