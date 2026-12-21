import ACSP.PELRealHom

/-! # The polarized domain is one real conjugacy class -/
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
local instance : NumberField E := NumberField.of_module_finite F E
local notation "T" => ℝ ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
variable (ha : ∀ ν : F →+* ℝ, ν a < 0) (d : Fin 3 → Fˣ)
open Geometric
local notation "B" => LinearMap.BilinForm.baseChange ℝ (pairing δ (diagonalForm a d))
open QuasiSplit
variable (σ : F →+* ℝ) (neg : σ (d 0).val < 0) (pos : ∀ i, i ≠ 0 → 0 < σ (d i).val)
    (other : ∀ ν : F →+* ℝ, ν ≠ σ → ∀ i, 0 < ν (d i).val)

omit [IsTotallyReal F] in
theorem hodge_equivariant (L M : RealStructures a d) (g : groupOver ℝ a d)
    (h : Conjugates d L M g) (z : ℂˣ) :
    hodgeHom d M z = g * hodgeHom d L z * g⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  apply pelAction_injective ℝ d
  rw [map_mul,map_mul]
  refine Prod.ext (Units.ext ?_) (LinearEquiv.ext ?_)
  · simp only [Prod.fst_mul,Units.val_mul,hodge_multiplier,mul_comm]
  intro x
  change (pelAction ℝ a d (hodgeHom d M z)).2 ((pelAction ℝ a d g).2 x) =
    (pelAction ℝ a d g).2 ((pelAction ℝ a d (hodgeHom d L z)).2 x)
  rw [hodge_action,hodge_action,h x,map_add,map_smul,map_smul]

include ha neg pos other in
theorem hodge_orbit (L : RealStructures a d) :
    Set.range (hodgeHom (a := a) d) =
      {h | ∃ g : groupOver ℝ a d, ∀ z, h z = g * hodgeHom d L z * g⁻¹} := by
  ext h
  constructor
  · rintro ⟨M,rfl⟩
    obtain ⟨g,_,hg⟩ := (real_isometry_orbit ha d σ neg pos other).2 L M
    exact ⟨g,hodge_equivariant d L M g hg⟩
  rintro ⟨g,hg⟩
  obtain ⟨M,hM,_⟩ := conjugate_structure ha d σ L g
  exact ⟨M,MonoidHom.ext fun z => (hodge_equivariant d L M g hM z).trans (hg z).symm⟩

end
end ACSP.Picard.Sim.PEL

