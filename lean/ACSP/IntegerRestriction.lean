import ACSP.IntegerCompletion

/-! # Integer reductions after restricting scalars from the ring of integers -/
namespace ACSP.Arithmetic.Principal
open Matrix Module NumberField
noncomputable section
variable {Γ T : Type} [Group Γ] [Fintype T] [DecidableEq T]

theorem all_vectors (A : Γ →* Module.End ℤ (T → ℤ)) (n : ℕ+) (g : Γ) :
    g ∈ (subgroup A n).toSubgroup ↔
      ∀ x : T → ℤ, ∃ y, A g x - x = n.val • y := by
  rw [test]
  refine ⟨?_,fun h j => h (Pi.single j 1)⟩
  intro h x
  choose y hy using h
  refine ⟨∑ i : T, x i • y i,?_⟩
  have e : ∑ i : T, x i • Pi.single i (1:ℤ) = x := by
    simpa only [Pi.basisFun_apply,Pi.basisFun_repr] using (Pi.basisFun ℤ T).sum_repr x
  conv_lhs => rw [← e,map_sum,← Finset.sum_sub_distrib]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,← smul_sub,hy,smul_comm]

variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [NumberField F]
local notation "O" => 𝓞 F
local notation "J" => (Free.ChooseBasisIndex ℤ (𝓞 F) × I)
open scoped Classical

def integerBasis (I F : Type) [Fintype I] [Field F] [NumberField F] :
    (I → 𝓞 F) ≃ₗ[ℤ] (Free.ChooseBasisIndex ℤ (𝓞 F) × I → ℤ) :=
  ((RingOfIntegers.basis F).smulTower (Pi.basisFun (𝓞 F) I)).equivFun

local notation "b" => integerBasis I F

def restrictIntegers (A : Γ →* Matrix I I O) : Γ →* Module.End ℤ (J → ℤ) where
  toFun g := (b).conj ((toLin' (A g)).restrictScalars ℤ)
  map_one' := by
    apply LinearMap.ext
    intro x
    change b (A 1 *ᵥ (b).symm x) = x
    rw [map_one,one_mulVec,LinearEquiv.apply_symm_apply]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    change b (A (g*h) *ᵥ (b).symm x) = b (A g *ᵥ (b).symm (b (A h *ᵥ (b).symm x)))
    rw [map_mul,LinearEquiv.symm_apply_apply,mulVec_mulVec]

theorem restrict_test (A : Γ →* Matrix I I O) (n : ℕ+) (g : Γ) :
    g ∈ (subgroup (restrictIntegers A) n).toSubgroup ↔
      ∀ i j, (n.val : O) ∣ (A g - 1) i j := by
  rw [all_vectors]
  constructor
  · intro h i j
    let v : I → O := Pi.single j 1
    obtain ⟨y,hy⟩ := h (b v)
    change b (A g *ᵥ (b).symm (b v)) - b v = n.val • y at hy
    rw [LinearEquiv.symm_apply_apply,← map_sub,← LinearEquiv.eq_symm_apply,map_nsmul] at hy
    have e : (A g - 1) *ᵥ v = n.val • (b).symm y := by rw [sub_mulVec,one_mulVec,hy]
    rw [show v = Pi.single j 1 from rfl,mulVec_single_one] at e
    exact ⟨(b).symm y i,by simpa only [col_apply,Pi.smul_apply,nsmul_eq_mul] using congrFun e i⟩
  intro h x
  choose Y hY using h
  let M := Matrix.of Y
  have e : A g - 1 = n.val • M := by
    apply Matrix.ext
    intro i j
    rw [Matrix.smul_apply,nsmul_eq_mul]
    exact hY i j
  refine ⟨b (M *ᵥ (b).symm x),?_⟩
  change b (A g *ᵥ (b).symm x) - x = _
  have z := congrArg (fun m : Matrix I I O => b (m *ᵥ (b).symm x)) e
  simpa only [sub_mulVec,one_mulVec,map_sub,LinearEquiv.apply_symm_apply,Matrix.smul_mulVec,
    map_nsmul] using z

end
end ACSP.Arithmetic.Principal
