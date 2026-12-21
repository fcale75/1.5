import ACSP.IntegralMatrixTest

/-! # Recognizing the congruence kernel by local matrix entries -/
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

variable {U : Type} [Group U] [TopologicalSpace U] {j : Γ →* U} {A : Γ →* Matrix I I F}

structure MatrixLevels (j : Γ →* U) (A : Γ →* Matrix I I F) where
  localMat : ∀ v : Pl, U →* Matrix I I (v.adicCompletion F)
  entries : ∀ v i k, Continuous (fun g => localMat v g i k)
  integral : ∀ v g i k, localMat v g i k ∈ v.adicCompletionIntegers F
  separates : ∀ g, (∀ v, localMat v g = 1) → g = 1
  agrees : ∀ v g i k, localMat v (j g) i k = algebraMap F (v.adicCompletion F) (A g i k)

namespace MatrixLevels
variable (M : MatrixLevels j A)

theorem rational_integral (M : MatrixLevels j A) (g : Γ) (i k : I) :
    A g i k ∈ (ι₀).range := by
  rw [integer_iff]
  intro v
  rw [← M.agrees]
  exact M.integral v _ _ _

def action (M : MatrixLevels j A) : Γ →* Module.End ℤ (J → ℤ) :=
  integerAction A M.rational_integral

def level (n : ℕ+) : Set U :=
  {g | ∀ i k, ∀ v : Pl, algebraMap F (v.adicCompletion F) (n.val:F)⁻¹ *
    (M.localMat v g - 1) i k ∈ v.adicCompletionIntegers F}

theorem level_iff (g : Γ) (n : ℕ+) :
    g ∈ (subgroup M.action n).toSubgroup ↔ j g ∈ M.level n := by
  rw [action,integerAction_test]
  simp only [level,Set.mem_ofPred_eq,Matrix.sub_apply,Matrix.one_apply,M.agrees,
    map_mul,map_sub,apply_ite (algebraMap F _),map_one,map_zero]

theorem level_clopen (n : ℕ+) : IsClopen (M.level n) := by
  let a (v : Pl) := algebraMap F (v.adicCompletion F) (n.val:F)⁻¹
  let S := {v : Pl | a v ∉ v.adicCompletionIntegers F}
  have fin : S.Finite := eventually_cofinite.mp (algebraMap F 𝔸ᶠ[F] (n.val:F)⁻¹).eventually
  let _ := fin.fintype
  have e : M.level n = ⋂ i : I, ⋂ k : I, ⋂ w : S,
      {g | a w.val * (M.localMat w.val g - 1) i k ∈ w.val.adicCompletionIntegers F} := by
    ext g
    simp only [level,Set.mem_iInter,Set.mem_ofPred_eq]
    refine ⟨fun h i k w => h i k w.val,?_⟩
    intro h i k v
    by_cases hv : a v ∈ v.adicCompletionIntegers F
    · apply mul_mem hv
      rw [Matrix.sub_apply]
      exact sub_mem (M.integral v g i k) (by simpa only [map_one] using M.integral v 1 i k)
    exact h i k ⟨v,hv⟩
  rw [e]
  refine isClopen_iInter_of_finite fun i => isClopen_iInter_of_finite fun k =>
    isClopen_iInter_of_finite fun w => ?_
  have c : IsClopen (w.val.adicCompletionIntegers F : Set (w.val.adicCompletion F)) :=
    ⟨Valued.isClosed_integer _,Valued.isOpen_integer _⟩
  exact c.preimage (continuous_const.mul ((M.entries w.val i k).sub continuous_const))

theorem level_intersection (g : U) : (∀ n, g ∈ M.level n) ↔ g = 1 := by
  constructor
  · intro h
    apply M.separates
    intro v
    apply sub_eq_zero.mp
    exact Matrix.ext fun i k => IntegralRows.all_divisible v _ (fun n => h n i k v)
  rintro rfl n i k v
  rw [map_one,sub_self,Matrix.zero_apply,mul_zero]
  exact zero_mem _

end MatrixLevels
end
end ACSP.Arithmetic.Principal
