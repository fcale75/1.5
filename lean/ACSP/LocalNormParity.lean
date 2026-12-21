import ACSP.IntegralAdeles
import ACSP.NearestScalar
import ACSP.CompletedResidue
import ACSP.PrimeTopology

/-! # Parity of valuations and the choice of a quaternionic unit -/
namespace ACSP.LocalQuaternion
open ACSP.Hermitian Module
noncomputable section

def SquareSize {L : Type} [NormedField L] (x : L) : Prop :=
  ∃ k : L, ‖x‖ = ‖k‖^2

open NumberField IsDedekindDomain HeightOneSpectrum
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "O" => v.adicCompletionIntegers F

open WithZero

theorem square_size {x : K} (n : ℤ) (e : Valued.v x = exp (2*n)) : SquareSize x := by
  obtain ⟨π,h,_⟩ := LocalHamilton.uniformizer v
  refine ⟨π.val ^ (-n),?_⟩
  rw [← norm_pow]
  have val : Valued.v x = Valued.v ((π.val ^ (-n))^2) := by
    rw [map_pow,map_zpow₀,h,← exp_zsmul,← exp_nsmul,e]
    congr 1
    simp [two_mul]
  exact le_antisymm (Valued.toNormedField.norm_le_iff.mpr val.le)
    (Valued.toNormedField.norm_le_iff.mpr val.ge)

theorem parity {x y : K} (nx : x ≠ 0) (ny : y ≠ 0) :
    SquareSize x ∨ SquareSize y ∨ SquareSize (y/x) := by
  let i := log (Valued.v x)
  let j := log (Valued.v y)
  have ex : Valued.v x = exp i := (exp_log (Valued.v.ne_zero_iff.mpr nx)).symm
  have ey : Valued.v y = exp j := (exp_log (Valued.v.ne_zero_iff.mpr ny)).symm
  by_cases a : i % 2 = 0
  · exact Or.inl (square_size v (i/2) (ex.trans (congrArg exp (by omega))))
  by_cases b : j % 2 = 0
  · exact Or.inr (Or.inl (square_size v (j/2) (ey.trans (congrArg exp (by omega)))))
  right; right
  apply square_size v ((j-i)/2)
  rw [map_div₀,ey,ex,← exp_sub]
  congr 1
  omega

variable {D : Type} [DivisionRing D] [Algebra (v.adicCompletion F) D] [StarRing D]
    (B : QuaternionModel (v.adicCompletion F) D)

theorem unit_away :
    ∃ u : D, ‖B.nrd u‖ = 1 ∧ ∀ c : K, 1 ≤ ‖B.nrd (u - algebraMap (K) D c)‖ := by
  let := B.divisionNorm
  let := B.divisionAlgebra
  have : FiniteDimensional (K) D := B.vector.finiteDimensional
  have := FiniteIdeles.proper v
  have dim : 2 < finrank (K) D := by rw [← B.vector.finrank_eq]; simp
  have n (x : D) : ‖x‖^2 = ‖B.nrd x‖ := Real.sq_sqrt (norm_nonneg _)
  have sq {x : D} (h : SquareSize (B.nrd x)) : ∃ r : K, ‖x‖ = ‖r‖ := by
    obtain ⟨r,e⟩ := h
    exact ⟨r,(sq_eq_sq₀ (norm_nonneg x) (norm_nonneg r)).mp ((n x).trans e)⟩
  have size (x y : D) (nx : x ≠ 0) (ny : y ≠ 0) :
      (∃ r : K, ‖x‖ = ‖r‖) ∨ (∃ r : K, ‖y‖ = ‖r‖) ∨ ∃ r : K, ‖y/x‖ = ‖r‖ := by
    have ax := mt (B.nrd_eq_zero x).mp nx
    rcases parity v ax (mt (B.nrd_eq_zero y).mp ny) with h|h|h
    · exact Or.inl (sq h)
    · exact Or.inr (Or.inl (sq h))
    have e : B.nrd (y/x) = B.nrd y / B.nrd x := by
      rw [eq_div_iff ax,← B.nrd_mul,div_mul_cancel₀ _ nx]
    exact Or.inr (Or.inr (sq (e.symm ▸ h)))
  obtain ⟨u,one,far⟩ := separated dim size
  refine ⟨u,by rw [← n,one,one_pow],fun c => ?_⟩
  rw [← n]
  exact one_le_pow₀ (far c)

end
end ACSP.LocalQuaternion

