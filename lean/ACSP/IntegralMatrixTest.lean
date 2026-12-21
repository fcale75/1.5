import ACSP.IntegerRestriction

/-! # Integral matrices and the entrywise test at finite places -/
namespace ACSP.Arithmetic.Principal
open Matrix Module NumberField IsDedekindDomain HeightOneSpectrum Filter Topology
open scoped Classical NumberField.AdeleRing
noncomputable section
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero FiniteIdeles.proper
variable {Γ F I : Type} [Group Γ] [Field F] [NumberField F] [Fintype I] [DecidableEq I]
local notation "O" => 𝓞 F
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "ι₀" => algebraMap (𝓞 F) F
local notation "J" => (Free.ChooseBasisIndex ℤ (𝓞 F) × I)

theorem integer_iff (z : F) : z ∈ (ι₀).range ↔
    ∀ v : Pl, algebraMap F (v.adicCompletion F) z ∈ v.adicCompletionIntegers F := by
  constructor
  · rintro ⟨x,rfl⟩ v
    exact coe_algebraMap_mem (𝓞 F) F v _
  intro h
  apply mem_integers_of_valuation_le_one
  intro v
  rw [← adicCompletion.valued_coe F v]
  exact h v

theorem divisible_iff (z : O) (n : ℕ+) : (n.val : O) ∣ z ↔
    ∀ v : Pl, algebraMap F (v.adicCompletion F) ((n.val : F)⁻¹ * ι₀ z) ∈ v.adicCompletionIntegers F := by
  rw [← integer_iff]
  have nz := Nat.cast_ne_zero (R := F) |>.mpr n.ne_zero
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x,by rw [map_mul,map_natCast,inv_mul_cancel_left₀ nz]⟩
  rintro ⟨x,hx⟩
  exact ⟨x,IsFractionRing.injective O F (by rw [map_mul,map_natCast,hx,← mul_assoc,mul_inv_cancel₀ nz,one_mul])⟩

variable (A : Γ →* Matrix I I F)
    (int : ∀ g i j, A g i j ∈ (algebraMap (𝓞 F) F).range)

def integralMatrix : Γ →* Matrix I I O := by
  let a (g : Γ) : Matrix I I O := Matrix.of (fun i j => (int g i j).choose)
  have inj : Function.Injective ((ι₀).mapMatrix (m := I)) :=
    Matrix.map_injective (IsFractionRing.injective O F)
  have e (g : Γ) : (ι₀).mapMatrix (a g) = A g := Matrix.ext (fun i j => (int g i j).choose_spec)
  exact { toFun := a
          map_one' := inj (by rw [e,map_one,map_one])
          map_mul' := fun g h => inj (by rw [e,map_mul,map_mul,e,e]) }

theorem integralMatrix_apply (g : Γ) (i j : I) :
    ι₀ (integralMatrix A int g i j) = A g i j := (int g i j).choose_spec

def integerAction : Γ →* Module.End ℤ (J → ℤ) := restrictIntegers (integralMatrix A int)

theorem integerAction_injective (inj : Function.Injective A) :
    Function.Injective (integerAction A int) := by
  intro g h e
  apply inj
  apply Matrix.ext
  intro i j
  let b := integerBasis I F
  have eq := DFunLike.congr_fun e (b (Pi.single j 1))
  change b (integralMatrix A int g *ᵥ b.symm (b (Pi.single j 1))) =
    b (integralMatrix A int h *ᵥ b.symm (b (Pi.single j 1))) at eq
  rw [LinearEquiv.symm_apply_apply,mulVec_single_one,mulVec_single_one] at eq
  rw [← integralMatrix_apply A int g,← integralMatrix_apply A int h]
  exact congrArg (ι₀) (congrFun (b.injective eq) i)

theorem integerAction_test (n : ℕ+) (g : Γ) :
    g ∈ (subgroup (integerAction A int) n).toSubgroup ↔
      ∀ i j, ∀ v : Pl, algebraMap F (v.adicCompletion F) ((n.val : F)⁻¹ * (A g - 1) i j) ∈
        v.adicCompletionIntegers F := by
  rw [integerAction,restrict_test]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [divisible_iff,Matrix.sub_apply,map_sub,integralMatrix_apply,Matrix.sub_apply]
  simp only [Matrix.one_apply,apply_ite (ι₀),map_one,map_zero]

end
end ACSP.Arithmetic.Principal
