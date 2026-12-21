import ACSP.GeometricSimilitudes

/-! # Solving for the matrix at the conjugate embedding -/
namespace ACSP.Picard.Sim.Geometric
open Matrix NumberField Hermitian.QuaternionModel QuadraticAlgebra
open scoped Matrix MatrixGroups
noncomputable section
variable {F K : Type} [Field F] [NumberField F] [Field K] [CharZero K]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
local notation "I" => F →ₐ[ℚ] K
local notation "T" => (QuadraticAlgebra F a 0) →ₐ[ℚ] K
local notation "L" => GL (Fin 3) K
local notation "P" => ProjGenLinGroup (Fin 3) K
variable (d : Fin 3 → Fˣ)

omit [CharZero K] in
theorem companion (H X : L) (m : Kˣ) :
    ∃ Y : L, X.valᵀ * H.val * Y.val = m.val • H.val := by
  let t : L := ⟨X.valᵀ,(X⁻¹).valᵀ,by rw [← transpose_mul,Units.inv_mul,transpose_one],
    by rw [← transpose_mul,Units.mul_inv,transpose_one]⟩
  let c := GeneralLinearGroup.scalar (Fin 3) m
  refine ⟨(t * H)⁻¹ * (c * H),?_⟩
  change (t * H).val * _ = _
  rw [← Units.val_mul,mul_inv_cancel_left,Units.val_mul,
    show c.val = m.val • (1 : Matrix (Fin 3) (Fin 3) K) by
      rw [smul_one_eq_diagonal,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply],Matrix.smul_mul,one_mul]

theorem coordinates_surjective (s : (I) → (T)) (hs : Section s) :
    Function.Surjective (coordinates d s) := by
  classical
  rintro ⟨m,X⟩
  choose Y hy using fun i => companion (gramAt d i) (X i) m
  let A := fun τ : T => if τ = s (below τ) then X (below τ) else Y (below τ)
  have left (i : I) : A (s i) = X i := by simp [A,hs i]
  have right (i : I) : A (bar (s i)) = Y i := by simp [A,below_bar,hs i,bar_ne]
  have eq (τ : T) :
      (A τ).valᵀ * (gramAt d (below τ)).val * (A (bar τ)).val =
        m.val • (gramAt d (below τ)).val := by
    generalize e : below τ = i
    rcases pair (e.trans (hs i).symm) with u | u
    · rw [u,left,right,hy]
    rw [u,right,bar_bar,left]
    have h := congrArg Matrix.transpose (hy i)
    rwa [transpose_mul,transpose_mul,transpose_transpose,transpose_smul,gram_symmetric,← mul_assoc] at h
  refine ⟨⟨(m,A),eq⟩,Prod.ext rfl ?_⟩
  exact funext left

def splitEquiv (s : (I) → (T)) (hs : Section s) :
    points a d K ≃* Kˣ × ((I) → (L)) :=
  MulEquiv.ofBijective _ ⟨coordinates_injective d s hs,coordinates_surjective d s hs⟩

end
end ACSP.Picard.Sim.Geometric
