import ACSP.PELRealExtension
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-! # The real polarization is the scalar extension of the trace pairing -/
namespace ACSP.Picard.Sim.PEL
open Matrix NumberField Hermitian.QuaternionModel NegativeLines QuadraticAlgebra
open scoped Matrix ComplexConjugate
noncomputable section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)
local instance : NumberField E := NumberField.of_module_finite F E
variable (ha : ∀ ν : F →+* ℝ, ν a < 0) (d : Fin 3 → Fˣ)

open Inversion.Index Module
open scoped TensorProduct
variable {J : Type} [Fintype J] (b : Basis J ℚ F) (φ : J → (QuadraticAlgebra F a 0 →+* ℂ))
    (ext : ∀ j, extendsReal (φ j) (real b j)) (pos : ∀ j, 0 < (φ j (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)).im)
local notation "V" => Fin 3 → QuadraticAlgebra F a 0
local notation "W" => J → Fin 3 → ℂ

local notation "B" => pairing δ (diagonalForm a d)
local notation "C" => (fun j i => real b j (Units.val (d i)))
local notation "U" => (fun j => φ j δ)

include ha ext in
theorem trace_coordinates (x y : V) :
    (pairing δ (diagonalForm a d) x y : ℝ) =
      realPair C U (embed φ x) (embed φ y) := by
  rw [pairing_apply,cm_trace ha b φ ext,realPair]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have e : (φ j) ∘ (diagonalForm a d *ᵥ star y) =
      (φ j).mapMatrix (diagonalForm a d) *ᵥ (fun i => conj (φ j (y i))) := by
    have h : (φ j) ∘ star y = (fun i => conj (φ j (y i))) :=
      funext fun i => conjugate_quadratic ha _ _
    rw [← h]
    exact funext fun i => (φ j).map_mulVec _ _ i
  rw [map_mul,RingHom.map_dotProduct,e,form_at (ext j),dotProduct,Finset.mul_sum,
    Complex.re_sum,Finset.mul_sum]
  simp only [Function.comp_apply,mulVec_diagonal]
  rfl

include ha ext in
theorem involution_positive (z : E) (ne : z ≠ 0) :
    0 < Algebra.trace ℚ E (z * star z) := by
  have h : 0 < (Algebra.trace ℚ E (z * star z) : ℝ) := by
    rw [cm_trace ha b φ ext]
    have : Nonempty J := Fintype.card_pos_iff.mp
      ((finrank_eq_card_basis b) ▸ (finrank_pos : 0 < finrank ℚ F))
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro j _
    rw [map_mul,conjugate_quadratic ha,Complex.mul_conj,Complex.ofReal_re]
    exact mul_pos (by norm_num) (Complex.normSq_pos.mpr ((map_ne_zero _).mpr ne))
  exact_mod_cast h

section
variable (c : J → Fin 3 → ℝ) (u : J → ℂ)

def archPair : LinearMap.BilinForm ℝ (W) where
  toFun x := {
    toFun y := realPair c u x y
    map_add' y z := by
      simp only [realPair,Pi.add_apply,map_add,mul_add,Complex.add_re,Finset.sum_add_distrib]
    map_smul' r y := by
      simp only [realPair,Pi.smul_apply,Complex.real_smul,map_mul,Complex.conj_ofReal,
        RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
      rw [mul_left_comm (c j i : ℂ),mul_left_comm (x j i),mul_left_comm (u j),
        Complex.re_ofReal_mul,mul_left_comm] }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,realPair,Pi.add_apply,
      add_mul,mul_add,Complex.add_re,Finset.sum_add_distrib]
  map_smul' r x := by
    apply LinearMap.ext
    intro y
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,realPair,Pi.smul_apply,
      Complex.real_smul,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
    rw [mul_assoc (r:ℂ),mul_left_comm (u j),Complex.re_ofReal_mul,mul_left_comm]

end

include ha ext in
theorem trace_extension (x y : ℝ ⊗[ℚ] (V)) :
    LinearMap.BilinForm.baseChange ℝ B x y =
      archPair C U ((embed φ).liftBaseChange ℝ x) ((embed φ).liftBaseChange ℝ y) := by
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => simp only [map_add,LinearMap.add_apply,hx,hz]
  | tmul r x =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add,hy,hz]
    | tmul s y =>
      rw [LinearMap.BilinForm.baseChange_tmul,LinearMap.liftBaseChange_tmul,
        LinearMap.liftBaseChange_tmul,map_smul (archPair C U),LinearMap.smul_apply,map_smul,
        smul_eq_mul,smul_eq_mul,Rat.smul_def]
      change (pairing δ (diagonalForm a d) x y : ℝ) * (r*s) =
        r * (s * realPair C U (embed φ x) (embed φ y))
      rw [trace_coordinates ha d b φ ext]
      ring

end
end ACSP.Picard.Sim.PEL
