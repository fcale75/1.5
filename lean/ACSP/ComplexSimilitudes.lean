import ACSP.MajorantScale
import ACSP.SplitIntegralEntries

/-!
# The rational group acts by complex similitudes of positive multiplier

The sign follows by taking determinants in odd dimension. In
particular every rational similitude preserves the negative lines.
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

def mat (g : Γ) := φ.mapMatrix g.val.2.val

def multiplier (g : Γ) : ℝ := g.val.1.val

omit [StarRing E] [Algebra ℚ E] in
theorem map_witt : φ.mapMatrix (witt (1:E)) = H := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witt]

include st in
theorem mat_eq (g : Γ) :
    (mat φ g)ᵀ * H * (mat φ g).map conj = (multiplier g : ℂ) • H := by
  have c : φ.mapMatrix ((starRingEnd E).mapMatrix g.val.2.val) = (mat φ g).map conj :=
    Matrix.ext fun i j => st _
  have eq := congrArg φ.mapMatrix (show preservesUpTo (witt (1:E)) g.val from g.property)
  change φ.mapMatrix (_ * _ * _) = φ.mapMatrix (_ • _) at eq
  rw [map_mul,map_mul,c,map_witt] at eq
  refine eq.trans ?_
  conv_rhs => rw [← map_witt φ]
  ext i j
  simp [multiplier]

theorem pair_matrix (x y : V) : pair x y = x ⬝ᵥ H *ᵥ (conj ∘ y) := by
  simp [pair,witt,dotProduct,mulVec,Fin.sum_univ_succ,add_assoc]

include st in
theorem pair_move (g : Γ) (x y : V) :
    pair (mat φ g *ᵥ x) (mat φ g *ᵥ y) = (multiplier g : ℂ) * pair x y := by
  have e : conj ∘ (mat φ g *ᵥ y) = (mat φ g).map conj *ᵥ (conj ∘ y) :=
    funext fun i => RingHom.map_mulVec _ _ _ i
  rw [pair_matrix,e,← vecMul_transpose,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,
    mat_eq φ st,smul_mulVec,dotProduct_smul,pair_matrix]
  rfl

include st in
theorem form_move (g : Γ) (x : V) :
    form (mat φ g *ᵥ x) = multiplier g * form x := by
  rw [form,pair_move φ st]
  simp [Complex.mul_re,form]

include st in
theorem positive_multiplier (g : Γ) : 0 < multiplier g := by
  have nd : (witt (1:E)).det ≠ 0 := by simp [witt,Matrix.det_fin_three]
  have eq := congrArg φ (similitude_norm nd g.property)
  rw [map_mul,st,Complex.mul_conj,map_pow,
    show φ (algebraMap ℚ E g.val.1.val) = (multiplier g : ℂ) by simp [multiplier],
    ← Complex.ofReal_pow,Complex.ofReal_inj] at eq
  have pos := Complex.normSq_pos.mpr ((map_ne_zero φ).mpr
    (show g.val.2.val.det ≠ 0 from (GeneralLinearGroup.det g.val.2).ne_zero))
  by_contra! h
  exact (eq ▸ pos : 0 < multiplier g ^ 3).not_ge
    (by rw [pow_succ]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h)

end
end ACSP.Picard.NegativeLines
