import ACSP.PELGlobalDomain

/-! # Every real similitude has positive multiplier in dimension three -/
namespace ACSP.Picard.Sim.PEL
open Matrix NegativeLines
open scoped ComplexConjugate Matrix
noncomputable section
local notation "ι" => Complex.I
open NumberField Hermitian.QuaternionModel Inversion.Index Module
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)
local instance realMultiplierField : NumberField E := NumberField.of_module_finite F E
local notation "T" => ℝ ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
variable (ha : ∀ ν : F →+* ℝ, ν a < 0) (d : Fin 3 → Fˣ)
open Geometric
local notation "B" => LinearMap.BilinForm.baseChange ℝ (pairing δ (diagonalForm a d))

local notation "A" => ℝ ⊗[ℚ] (QuadraticAlgebra F a 0)

theorem ternary_similarity {K : Type} [CommRing K] {H X : Matrix (Fin 3) (Fin 3) K}
    {j : K →+* K} {m : K} (nd : IsUnit H.det) (h : Xᵀ * H * j.mapMatrix X = m • H) :
    X.det * j X.det = m^3 := by
  have eq := congrArg Matrix.det h
  rw [det_mul,det_mul,det_transpose,← RingHom.map_det,det_smul,Fintype.card_fin,
    mul_right_comm] at eq
  exact nd.mul_left_inj.mp eq

theorem ternary_group_norm {K S : Type} [CommRing K] [CommRing S]
    (H : Matrix (Fin 3) (Fin 3) K) (j : K →+* K) (u : S →+* K)
    (nd : IsUnit H.det) (g : preservingGroup S H j u) :
    g.val.2.val.det * j g.val.2.val.det = (u g.val.1.val)^3 :=
  ternary_similarity (X := g.val.2.val) (j := j) (m := u g.val.1.val) nd g.property

omit [IsTotallyReal F] in
theorem matrixOver_unit {S : Type} [CommRing S] [Algebra ℚ S] :
    IsUnit (matrixOver a d S).det := by
  let X := GeneralLinearGroup.map (algebraMap F E) (gramMatrix d)
  let Y := GeneralLinearGroup.map
    (Algebra.TensorProduct.includeRight : E →ₐ[ℚ] (S ⊗[ℚ] (QuadraticAlgebra F a 0))).toRingHom X
  exact (GeneralLinearGroup.det Y).isUnit

omit [IsTotallyReal F] in
theorem real_norm_identity {S : Type} [CommRing S] [Algebra ℚ S] (g : groupOver S a d) :
    g.val.2.val.det * starOver a S g.val.2.val.det =
      (g.val.1.val ⊗ₜ[ℚ] (1:E))^3 := by
  unfold groupOver at g
  have h := (fun (H : Matrix (Fin 3) (Fin 3) (S ⊗[ℚ] (QuadraticAlgebra F a 0)))
      (j : _ →+* _) (u : S →+* _) (x : preservingGroup S H j u) =>
    fun h => ternary_group_norm H j u h x) _ _ _ g
  exact h (matrixOver_unit (a := a) (S := S) d)

include ha in
theorem real_multiplier_positive (ψ : E →+* ℂ) (g : groupOver ℝ a d) :
    0 < (pelAction ℝ a d g).1.val := by
  let u : (A) →ₐ[ℝ] ℂ := AlgHom.liftEquiv ℚ ℝ E ℂ ψ.toRatAlgHom
  let f := u.toRingHom
  have star_f (x : A) : f (starOver a ℝ x) = conj (f x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
    | tmul r z =>
      rw [starOver,Algebra.TensorProduct.map_tmul]
      change f (r ⊗ₜ[ℚ] star z) = _
      rw [show f (r ⊗ₜ[ℚ] star z) = r • ψ (star z) from AlgHom.liftEquiv_tmul ψ.toRatAlgHom _ _,
        show f (r ⊗ₜ[ℚ] z) = r • ψ z from AlgHom.liftEquiv_tmul ψ.toRatAlgHom _ _,
        conjugate_quadratic ha,Complex.real_smul,Complex.real_smul,map_mul,Complex.conj_ofReal]
  have at_real (r : ℝ) : f (r ⊗ₜ[ℚ] (1:E)) = (r : ℂ) := u.commutes r
  have eq := congrArg f (real_norm_identity d g)
  rw [map_mul,star_f,Complex.mul_conj,map_pow,at_real,← Complex.ofReal_pow,
    Complex.ofReal_inj] at eq
  change 0 < g.val.1.val
  have p : 0 < g.val.1.val ^ 3 := eq ▸ Complex.normSq_pos.mpr
    ((GeneralLinearGroup.det g.val.2).isUnit.map f).ne_zero
  by_contra! h
  exact p.not_ge (by rw [pow_succ]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h)

end
end ACSP.Picard.Sim.PEL

