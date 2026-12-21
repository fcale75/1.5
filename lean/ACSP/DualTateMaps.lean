import ACSP.SemistableComparison
import ACSP.WeilDeligneMatrices

/-! # Transport of maps to Tate twists through the alternating form

In dimension two, conjugation by the alternating matrix identifies
the endomorphism algebras of a representation and its dual. The
determinant character cancels in the action on endomorphisms. -/
namespace ACSP.TwoLines
open Matrix OddDivision FiniteIdeles LocalInertia
open scoped Matrix
noncomputable section
local notation "L" => PadicAlgCl 2
variable {K I J : Type} [Field K] {π : Galois K →* GL (Fin 2) (PadicAlgCl 2)}
    {D : Filtered (PadicAlgCl 2) I J}

def alternatingTwo (k : Type) [Field k] : GL (Fin 2) k :=
  ⟨!![0,1;-1,0],!![0,-1;1,0],by ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two],by ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two]⟩

local notation "E" => matrixTransport (alternatingTwo L)

theorem alternating_dual (g : GL (Fin 2) L) :
    E g.val = g.val.det • (dualTwo g).val := by
  have h : E g.val * g.valᵀ = g.val.det • (1 : Two L) := by
    change (alternatingTwo L).val * g.val * ((alternatingTwo L)⁻¹).val * g.valᵀ = _
    ext i j
    simp only [Matrix.mul_apply,Fin.sum_univ_two,transpose_apply]
    fin_cases i <;> fin_cases j <;>
      simp [alternatingTwo,det_fin_two] <;> ring
  calc
    _ = E g.val * g.valᵀ * (g⁻¹).valᵀ := by
      rw [Matrix.mul_assoc,← transpose_mul,Units.inv_mul,transpose_one,mul_one]
    _ = _ := by rw [h,Matrix.smul_mul,one_mul]; rfl

theorem TateMap.dual_iff {n : ℕ} {A : Two L} :
    TateMap (dualTwo.comp π) n (E A) ↔ TateMap π n A := by
  unfold TateMap
  apply forall_congr'
  intro g
  rw [← (E).injective.eq_iff (a := A * (π g).val),map_smul,map_mul,map_mul,alternating_dual,
    Matrix.mul_smul,Matrix.smul_mul,smul_comm _ (π g).val.det]
  exact (smul_right_injective (Two L) (show (π g).val.det ≠ 0 from
    (GeneralLinearGroup.det (π g)).ne_zero)).eq_iff.symm

def TateComparison.dual (T : TateComparison π D) :
    TateComparison (dualTwo.comp π) D where
  image n A := T.image n ((E).symm A)
  full n X hx := by
    obtain ⟨A,ha,eq⟩ := T.full n X hx
    exact ⟨E A,TateMap.dual_iff.mpr ha,by rw [AlgEquiv.symm_apply_apply,eq]⟩
  zero n := by rw [map_zero,T.zero]
  faithful n A ha h := by
    apply (E).symm.injective
    rw [map_zero]
    exact T.faithful _ _ (TateMap.dual_iff.mp (by rwa [AlgEquiv.apply_symm_apply])) h
  comp n m A B ha hb := by
    rw [map_mul]
    exact T.comp _ _ _ _ (TateMap.dual_iff.mp (by rwa [AlgEquiv.apply_symm_apply]))
      (TateMap.dual_iff.mp (by rwa [AlgEquiv.apply_symm_apply]))

theorem NonzeroMonodromy.dual (h : NonzeroMonodromy π) :
    NonzeroMonodromy (dualTwo.comp π) := by
  obtain ⟨I,J,fin,D,ne,⟨T⟩⟩ := h
  exact ⟨I,J,fin,D,ne,⟨T.dual⟩⟩

end
end ACSP.TwoLines
