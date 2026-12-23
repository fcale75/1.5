import ACSP.HurwitzTraceIntertwiner
import Mathlib.Data.Matrix.Basis

/-! # The trace intertwiner is a symplectic similitude -/
namespace ACSP.Hurwitz.SymplecticTrace
open Matrix Sp
noncomputable section
variable {I K Γ : Type} [Fintype I] [DecidableEq I] [Field K] [Group Γ]
local notation "M₀" => Matrix (I ⊕ I) (I ⊕ I) K
local notation "G₀" => GroupSp I K
local notation "V₀" => Vec I K
variable {ρ τ : Γ →* GroupSp I K}
    (full : Function.Surjective ρ)
    (eq : ∀ x, (ρ x).val.trace = (τ x).val.trace)

theorem invariant_scalar (A : M₀) (inv : ∀ g : G₀, g.valᵀ * A * g.val = A) :
    ∃ c : K, A = c • J I K := by
  have comm (g : G₀) : g.val * (J I K * A) = J I K * A * g.val := by
    calc
      _ = g.val * (J I K * (g.valᵀ * A * g.val)) := by rw [inv]
      _ = _ := by
        simp only [← Matrix.mul_assoc]
        rw [SymplecticGroup.mem_iff.mp g.property]
  have central : J I K * A ∈ Set.range (Matrix.scalar (I ⊕ I)) := by
    apply Matrix.mem_range_scalar_of_commute_single
    intro i j _
    obtain ⟨g,h,e⟩ := difference (K := K) i j
    rw [← e]
    exact (show Commute g.val (J I K * A) from comm g).sub_left (comm h)
  obtain ⟨c,hc⟩ := central
  rw [Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal] at hc
  have t := congrArg (J I K * ·) hc
  rw [Matrix.mul_smul,mul_one,← Matrix.mul_assoc,J_squared,neg_mul,one_mul] at t
  exact ⟨-c,by rw [neg_smul,t,neg_neg]⟩

include full in
theorem invariant_pullback (P : M₀)
    (comm : ∀ g, (τ g).val * P = P * (ρ g).val) :
    ∀ g : G₀, g.valᵀ * (Pᵀ * J I K * P) * g.val = Pᵀ * J I K * P := by
  intro g
  obtain ⟨x,rfl⟩ := full g
  have tr := congrArg Matrix.transpose (comm x)
  rw [transpose_mul,transpose_mul] at tr
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← tr,Matrix.mul_assoc _ P,← comm]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (J I K),← Matrix.mul_assoc (τ x).valᵀ,
    ← Matrix.mul_assoc (τ x).valᵀ,SymplecticGroup.mem_iff'.mp (τ x).property]

include full eq in
theorem similitude [Finite K] (j : I ⊕ I) :
    ∃ (P : M₀) (c : Kˣ), Pᵀ * J I K * P = c.val • J I K ∧
      ∀ g, (τ g).val * P = P * (ρ g).val := by
  have : Nonempty (I ⊕ I) := ⟨j⟩
  obtain ⟨P,unit,comm⟩ := intertwiner full eq j
  obtain ⟨c,hc⟩ := invariant_scalar _ (invariant_pullback full P comm)
  have ju : IsUnit (J I K) :=
    IsUnit.of_mul_eq_one (-J I K) (by rw [mul_neg,J_squared,neg_neg])
  have ne : c ≠ 0 := by
    intro h
    rw [h,zero_smul] at hc
    exact (((P.isUnit_transpose.mpr unit).mul ju).mul unit).ne_zero hc
  exact ⟨P,Units.mk0 c ne,hc,comm⟩

end
end ACSP.Hurwitz.SymplecticTrace
