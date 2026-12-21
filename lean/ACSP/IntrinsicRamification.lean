import ACSP.QuaternionLocalTensor
import ACSP.RealSignature
import ACSP.RamifiedPrime

/-! # Ramification on the tensor product, independently of the generators -/
namespace ACSP.Hermitian.QuaternionModel
open Module QuaternionAlgebra Arithmetic Arithmetic.RealIsometries NumberField IsDedekindDomain
open scoped Quaternion TensorProduct
noncomputable section
variable {F D : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D)
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation

theorem division_real_iff (a b : ℝ) :
    NoZeroDivisors ℍ[ℝ,a,b] ↔ a < 0 ∧ b < 0 := by
  constructor
  · intro h
    constructor
    · by_contra! ha
      have sq := Real.sq_sqrt ha
      have eq : (⟨Real.sqrt a,1,0,0⟩ : ℍ[ℝ,a,b]) * ⟨Real.sqrt a,-1,0,0⟩ = 0 := by
        ext <;> simp [← pow_two,sq]
      rcases eq_zero_or_eq_zero_of_mul_eq_zero eq with z|z <;>
        simpa using congrArg imI z
    · by_contra! hb
      have sq := Real.sq_sqrt hb
      have eq : (⟨Real.sqrt b,0,1,0⟩ : ℍ[ℝ,a,b]) * ⟨Real.sqrt b,0,-1,0⟩ = 0 := by
        ext <;> simp [← pow_two,sq]
      rcases eq_zero_or_eq_zero_of_mul_eq_zero eq with z|z <;>
        simpa using congrArg imJ z
  rintro ⟨ha,hb⟩
  let C : QuaternionModel ℝ ℍ[ℝ,a,b] := ⟨a,b,AlgEquiv.refl,fun _ => rfl⟩
  constructor
  intro x y h
  by_cases nx : x = 0
  · exact Or.inl nx
  right
  have ne := (norm_positive C ha hb x nx).ne'
  have e : RealIsometries.norm C x • y = 0 := by
    rw [Algebra.smul_def,norm_scalar,star_comm_self.symm.eq,mul_assoc,h,mul_zero]
  exact (smul_eq_zero.mp e).resolve_left ne

def RealDivision (F D : Type) [Field F] [DivisionRing D] [Algebra F D] : Prop :=
  ∀ σ : F →+* ℝ, let _ := σ.toAlgebra
    NoZeroDivisors (ℝ ⊗[F] D)

theorem definite_iff_tensor : B.definite ↔ RealDivision F D := by
  unfold definite RealDivision
  apply forall_congr'
  intro σ
  let _ := σ.toAlgebra
  exact (division_real_iff (σ B.a) (σ B.b)).symm.trans (B.division_tensor ℝ).symm

variable [NumberField F]

theorem divisionAt_iff_tensor (v : Balls.Place F) :
    B.divisionAt v ↔ NoZeroDivisors (v.adicCompletion F ⊗[F] D) :=
  (B.division_tensor _).symm

theorem ramified_iff_tensor :
    Nonempty (RamifiedPrime B) ↔ ∃ v : Balls.Place F,
      (2 : 𝓞 F) ∉ v.asIdeal ∧ NoZeroDivisors (v.adicCompletion F ⊗[F] D) := by
  constructor
  · rintro ⟨r⟩
    exact ⟨r.v,r.odd,(B.divisionAt_iff_tensor r.v).mp r.division⟩
  rintro ⟨v,h,d⟩
  exact ⟨⟨v,h,(B.divisionAt_iff_tensor v).mpr d⟩⟩

end
end ACSP.Hermitian.QuaternionModel
