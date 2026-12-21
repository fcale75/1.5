import ACSP.DecomposePEL

/-! # Topological decomposition of the PEL group and the rational diagonal -/
namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix NumberField IsDedekindDomain Geometric Local Topology
open scoped Matrix NumberField.AdeleRing TensorProduct Classical
noncomputable section
local notation "S" => 𝔸ᶠ[ℚ]
local notation "P" => HeightOneSpectrum (𝓞 ℚ)
variable (t : ℕ) [Fact t.Prime]
local notation "k" => ℚ_[t]

variable {F : Type} [Field F] [NumberField F] {a : F}
    [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
local notation "T" => 𝔸ᶠ[ℚ] ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "D" => ℚ_[t] ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "π" => onTensor (auxProjection t) a
set_option maxHeartbeats 2300000

open NegativeLines Shear
variable (c : AdelicBase F) (d : Fin 3 → Fˣ)
local notation "G" => groupOver (S) a d
local notation "L" => groupOver k a d
local notation "U" => GL (Fin 3) (T)
local notation "X" => (S)ˣ × GL (Fin 3) (T)
local notation "B" => matrixOver a d (S)
local notation "p" => pushGroup d (auxProjection t) a

local notation "R" => pelAway c d t a

local notation "r" => replacePEL t c d a

open Auxiliary
local notation "H" => diagonalForm a d

theorem pel_projection_continuous (st : SplitAt E t) : Continuous (p) := by
  have hv : Continuous (fun x : G => x.val) := continuous_subtype_val
  apply IsEmbedding.subtypeVal.continuous_iff.mpr
  have hm := Units.continuous_iff.mp hv.fst
  have hg := Units.continuous_iff.mp hv.snd
  change Continuous fun x : G => ((p x).val.1,(p x).val.2)
  apply Continuous.prodMk
  · rw [Units.continuous_iff]
    exact ⟨(auxProjection_continuous t).comp hm.1,(auxProjection_continuous t).comp hm.2⟩
  rw [Units.continuous_iff]
  exact ⟨continuous_matrix fun i j =>
      (projection_tensor_continuous t a st).comp (hg.1.matrix_elem i j),
      continuous_matrix fun i j =>
      (projection_tensor_continuous t a st).comp (hg.2.matrix_elem i j)⟩

def decomposePELTop (st : SplitAt E t) :
    (G) ≃ₜ* ((R) × (L)) where
  toMulEquiv := decomposePEL t c d a
  continuous_toFun := by
    have ho : Continuous (omitPEL t c d a) := by
      apply IsEmbedding.subtypeVal.continuous_iff.mpr
      change Continuous fun g : G => (r (g,1)).val
      exact continuous_subtype_val.comp ((replacePEL_continuous t c d st).comp
        (continuous_id.prodMk (continuous_const (y := 1))))
    exact ho.prodMk (pel_projection_continuous t d st)
  continuous_invFun := by
    have h : Continuous (fun z : ↥(R) × ↥(L) => (⟨z.1.val,z.1.property.1⟩ : G)) :=
      (continuous_subtype_val.comp continuous_fst).subtype_mk _
    exact (replacePEL_continuous t c d st).comp (h.prodMk continuous_snd)

def pelRational (a : F) [Fact (∀ z : F, z^2 ≠ a + 0*z)] :
    GU (diagonalForm a d) →* groupOver (S) a d :=
  (pushGroup d (Algebra.ofId ℚ (S)) a).comp (rationalGroup a d).toMonoidHom

theorem decomposePEL_rational (st : SplitAt E t) (x : GU (H)) :
    decomposePELTop t c d st (pelRational d a x) =
      ((pelDiagonal c d t a).prod (rationalLocal d t st)) x := by
  apply Prod.ext
  · exact (omitPEL_agrees t c d (pelAdelicPoint d x) (pelDiagonal c d t a x)).mpr
      ((pelDiagonal_iff c d t x _).mp rfl)
  refine Subtype.ext (Prod.ext (Units.ext ?_) (Units.ext (Matrix.ext fun i j => ?_)))
  · exact (auxProjection t).commutes x.val.1.val
  change auxProjection t ((Algebra.ofId ℚ (S)) 1) ⊗ₜ[ℚ] (x.val.2.val i j) =
    (1:k) ⊗ₜ[ℚ] (x.val.2.val i j)
  rw [map_one,map_one]

end
end ACSP.Picard.Sim.Away.Quadratic

