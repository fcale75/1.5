import ACSP.CyclotomicTrace
import ACSP.WildInterchange

/-!
# A nonzero map to the inverse Tate twist

Use a row v with vN nonzero. The rows v, vN give a basis in
which N has just one nonzero entry. An intertwiner to a twist
then forces the two diagonal characters to differ by this twist.
The new basis is used only over the field of fractions.
-/
namespace ACSP.TwoLines
open Matrix OddDivision
open scoped Matrix
noncomputable section
variable {K W : Type} [Field K] [Group W]

abbrev Two (K : Type) := Matrix (Fin 2) (Fin 2) K

theorem nil_basis (N : Two K) (nz : N ≠ 0) (sq : N*N = 0) :
    ∃ B : GL (Fin 2) K, B.val * N = !![0,1;0,0] * B.val := by
  have e (i j : Fin 2) : N i 0*N 0 j + N i 1*N 1 j = 0 := by
    simpa only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.zero_apply] using
      congrArg (fun X : Two K => X i j) sq
  by_cases h : N 0 1 ≠ 0
  · let A := !![1,0;N 0 0,N 0 1]
    obtain ⟨B,eq⟩ := (isUnit_iff_isUnit_det A).mpr
      (isUnit_iff_ne_zero.mpr (by simpa [A,det_fin_two] using h))
    refine ⟨B,?_⟩
    rw [eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A,Matrix.mul_apply,Fin.sum_univ_two,e]
  have h' : N 1 0 ≠ 0 := by
    intro h'
    have zero := not_ne_iff.mp h
    have a : N 0 0 = 0 := by simpa [zero] using e 0 0
    have b : N 1 1 = 0 := by simpa [zero] using e 1 1
    apply nz
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a,b,zero,h']
  let A := !![0,1;N 1 0,N 1 1]
  obtain ⟨B,eq⟩ := (isUnit_iff_isUnit_det A).mpr
    (isUnit_iff_ne_zero.mpr (by simpa [A,det_fin_two] using h'))
  refine ⟨B,?_⟩
  rw [eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A,Matrix.mul_apply,Fin.sum_univ_two,e]

theorem triangular (ρ : W →* GL (Fin 2) K) (c : W → K)
    (N : Two K) (nz : N ≠ 0) (sq : N*N = 0)
    (act : ∀ g, N * (ρ g).val = c g • ((ρ g).val * N)) :
    ∃ α : W →* Kˣ, ∀ g, (ρ g).val.trace = (α g).val + (α g).val * c g ∧
      (ρ g).val.det = (α g).val * ((α g).val * c g) := by
  obtain ⟨B,hB⟩ := nil_basis N nz sq
  let σ := basisChange ρ B
  let J : Two K := !![0,1;0,0]
  have rev : N * (B⁻¹).val = (B⁻¹).val * J := by
    calc
      _ = (B⁻¹).val * ((B.val * N) * (B⁻¹).val) := by
        rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,Matrix.one_mul]
      _ = _ := by
        rw [hB,Matrix.mul_assoc _ B.val,← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.mul_one]
  have eq (g : W) : J * (σ g).val = c g • ((σ g).val * J) := by
    change J * ((B * ρ g * B⁻¹).val) = c g • (((B * ρ g * B⁻¹).val) * J)
    rw [Units.val_mul,Units.val_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
      show J * B.val = _ from hB.symm,Matrix.mul_assoc B.val N,act,Matrix.mul_smul,
      Matrix.smul_mul]
    simp only [Matrix.mul_assoc,rev]
  have left (g : W) : (σ g).val 1 0 = 0 := by
    simpa [J,Matrix.mul_apply,Fin.sum_univ_two] using congrArg (fun X : Two K => X 0 0) (eq g)
  have diag (g : W) : (σ g).val 1 1 = (σ g).val 0 0 * c g := by
    simpa [J,Matrix.mul_apply,Fin.sum_univ_two,mul_comm] using
      congrArg (fun X : Two K => X 0 1) (eq g)
  let a : W →* K := {
    toFun g := (σ g).val 0 0
    map_one' := by simp
    map_mul' g h := by simp [Matrix.mul_apply,Fin.sum_univ_two,left] }
  refine ⟨a.toHomUnits,fun g => ?_⟩
  rw [← trace_change B,← det_change B,trace_fin_two,det_fin_two]
  change (σ g).val 0 0 + (σ g).val 1 1 = _ ∧
    (σ g).val 0 0 * (σ g).val 1 1 - (σ g).val 0 1 * (σ g).val 1 0 = _
  rw [diag,left,mul_zero,sub_zero]
  exact ⟨rfl,rfl⟩

section Integral
variable {L : Type} [NormedField L] [IsUltrametricDist L]

def generic (ρ : W →* GL (Fin 2) (order L)) : W →* GL (Fin 2) L :=
  (GeneralLinearGroup.map (order L).subtype).comp ρ

theorem twist_matrix (ρ : W →* GL (Fin 2) (order L)) (c : W →* (order L)ˣ)
    (unit : ∀ g, 2 ∣ (c g).val - 1) (N : Two L) (nz : N ≠ 0) (sq : N*N = 0)
    (act : ∀ g, N * (generic ρ g).val = (c g).val.val • ((generic ρ g).val * N)) :
    TwistedPair ρ := by
  obtain ⟨α,h⟩ := triangular (generic ρ) (fun g => (c g).val.val) N nz sq act
  refine ⟨α,c,unit,fun g => ?_⟩
  have tr : (ρ g).val.trace.val = (generic ρ g).val.trace := by
    rw [trace_fin_two,trace_fin_two,Subring.coe_add]
    rfl
  have det : (ρ g).val.det.val = (generic ρ g).val.det := (order L).subtype.map_det (ρ g).val
  rw [tr,det]
  exact h g

end Integral

end
end ACSP.TwoLines
