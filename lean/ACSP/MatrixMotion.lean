import ACSP.MajorantBounds
import ACSP.LineAction
import ACSP.IntegralStabilizer

/-!
# Bounded matrix entries for translations between compact subsets

An isometry taking v to w identifies the two positive definite
forms. Apply the uniform estimate to the three standard vectors.
Over the rationals both embeddings of the imaginary quadratic
field give the same norms.
-/
namespace ACSP.Picard.NegativeLines
open Matrix
open scoped ComplexConjugate Matrix
noncomputable section
open ACSP.QuasiSplit ACSP.Picard.Sim
variable {E : Type} [Field E] [StarRing E] [Algebra ℚ E]
    (φ : E →+* ℂ) (st : ∀ x, φ (star x) = conj (φ x))
local notation "Γ" => GU (witt (1 : E))
local notation "H" => witt (1 : ℂ)

include st in
theorem majorant_move (g : Γ) (u : g.val.1 = 1) (v : Line) (z : V) :
    majorant (act φ st g v) (mat φ g *ᵥ z) = majorant v z := by
  have one : multiplier g = 1 := by simp [multiplier,u]
  apply majorant_preserved v _ (act_spec φ st g v)
  · rw [form_move φ st,one,one_mul]
  · rw [form_move φ st,one,one_mul]
  rw [pair_move φ st,one,Complex.ofReal_one,one_mul]

theorem bounded (all : ∀ (ψ : E →+* ℂ) x, ‖ψ x‖ = ‖φ x‖) :
    BoundedAtInfinity E (symmetricSpace φ st).D := by
  intro K L k l
  obtain ⟨M,hM⟩ := transfer_bound (K := K) (L := L) k l
  refine ⟨M,?_⟩
  rintro g hg ⟨v,hv,hw⟩ i j ψ
  rw [all]
  have h := hM v hv (act φ st g v) hw j _ (majorant_move φ st g hg v (basisVec j))
  rw [basisVec,mulVec_single_one] at h
  exact (norm_le_pi_norm ((mat φ g).col j) i).trans h

section
open NumberField
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Subsingleton (F →+* ℝ)]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "L" => QuadraticAlgebra F a 0

theorem equal_norms (ha : ∀ σ : F →+* ℝ, σ a < 0) (f g : L →+* ℂ) (x : L) :
    ‖g x‖ = ‖f x‖ := by
  have one (y : F) : g (algebraMap F L y) = f (algebraMap F L y) := by
    have r := IsTotallyReal.complexEmbedding_isReal (g.comp (algebraMap F L))
    have s := IsTotallyReal.complexEmbedding_isReal (f.comp (algebraMap F L))
    have e : r.embedding = s.embedding := Subsingleton.elim _ _
    exact (r.coe_embedding_apply y).symm.trans (by rw [e,s.coe_embedding_apply]; rfl)
  have e := one (QuadraticAlgebra.norm x)
  rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star,map_mul,map_mul,conjugate_quadratic ha,
    conjugate_quadratic ha,Complex.mul_conj,Complex.mul_conj,Complex.ofReal_inj,
    ← Complex.sq_norm,← Complex.sq_norm] at e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

end
end
end ACSP.Picard.NegativeLines
