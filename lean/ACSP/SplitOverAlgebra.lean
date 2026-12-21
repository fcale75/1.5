import ACSP.SimilitudeFunctor

/-! # Over a split field the unitary group functor has free matrix coordinates

The omitted block is the inverse transpose twisted by the Gram matrix
and the multiplier. The formula is valid over any commutative algebra.
-/
namespace ACSP.Picard.Sim.Geometric
open Matrix NumberField Hermitian.QuaternionModel QuadraticAlgebra Auxiliary NegativeLines
open scoped Matrix MatrixGroups TensorProduct
noncomputable section
variable {F K : Type} [Field F] [NumberField F] [Field K] [CharZero K]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
local notation "I" => F →ₐ[ℚ] K
local notation "T" => (QuadraticAlgebra F a 0) →ₐ[ℚ] K
local notation "C" => Fintype.card (T) = Module.finrank ℚ E
local notation "B" => K ⊗[ℚ] (QuadraticAlgebra F a 0)
variable (S : Type) [CommRing S] [Algebra K S] [Algebra ℚ S] [IsScalarTower ℚ K S]
local notation "R" => S ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "L" => GL (Fin 3) S
local notation "U" => GL (Fin 3) (R)
variable (d : Fin 3 → Fˣ)

omit [Algebra K S] [Algebra ℚ S] [IsScalarTower ℚ K S] in
theorem companion_ring (H X : L) (m : Sˣ) :
    ∃ Y : L, X.valᵀ * H.val * Y.val = m.val • H.val := by
  let t : L := ⟨X.valᵀ,(X⁻¹).valᵀ,by rw [← transpose_mul,Units.inv_mul,transpose_one],
    by rw [← transpose_mul,Units.mul_inv,transpose_one]⟩
  let c := GeneralLinearGroup.scalar (Fin 3) m
  refine ⟨(t * H)⁻¹ * (c * H),?_⟩
  change (t * H).val * _ = _
  rw [← Units.val_mul,mul_inv_cancel_left,Units.val_mul,
    show c.val = m.val • (1 : Matrix (Fin 3) (Fin 3) S) by
      rw [smul_one_eq_diagonal,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply],Matrix.smul_mul,one_mul]

theorem forget_surjective (count : C) (s : (I) → (T)) (hs : Section s) :
    Function.Surjective (forgetConjugates S d count s) := by
  classical
  rintro ⟨m,X⟩
  choose Y hy using fun i => companion_ring S (gramOver S d i) (X i) m
  let A := fun τ : T => if τ = s (below τ) then X (below τ) else Y (below τ)
  have left (i : I) : A (s i) = X i := by simp [A,hs i]
  have right (i : I) : A (bar (s i)) = Y i := by simp [A,below_bar,hs i,bar_ne]
  have eq (τ : T) :
      (A τ).valᵀ * (gramOver S d (below τ)).val * (A (bar τ)).val =
        m.val • (gramOver S d (below τ)).val := by
    generalize e : below τ = i
    rcases pair (e.trans (hs i).symm) with u | u
    · rw [u,left,right,hy]
    rw [u,right,bar_bar,left]
    have h := congrArg Matrix.transpose (hy i)
    rwa [transpose_mul,transpose_mul,transpose_transpose,transpose_smul,gramOver_symmetric,← mul_assoc] at h
  let Z := (blocks S count).symm A
  have spec : blocks S count Z = A := (blocks S count).apply_symm_apply A
  have hz : (m,Z) ∈ groupOver S a d := by
    rw [groupOver_iff,block_equations S d count,spec]
    exact eq
  refine ⟨⟨(m,Z),hz⟩,Prod.ext rfl (funext fun i => ?_)⟩
  exact (congrFun spec (s i)).trans (left i)

def splitOver (count : C) (s : (I) → (T)) (hs : Section s) :
    groupOver S a d ≃* Sˣ × ((I) → (L)) :=
  MulEquiv.ofBijective _ ⟨forget_injective S d count s hs,forget_surjective S d count s hs⟩

end
end ACSP.Picard.Sim.Geometric
