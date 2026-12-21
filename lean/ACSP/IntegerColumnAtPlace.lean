import ACSP.IntegerIsometries

/-! # Testing an integral column modulo n in the finite completions -/
namespace ACSP.Arithmetic.IntegralRows
open Topology Filter Hermitian Hermitian.QuaternionModel Module NumberField IsDedekindDomain HeightOneSpectrum
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) (I : Type)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "R" => RingOfIntegers.basis F
local notation "J" => Free.ChooseBasisIndex ℤ (𝓞 F)
local notation "T" => (I × Fin 4 × J)
variable [Fintype I] [DecidableEq I] (d : I → Fˣ)
local notation "H" => B.hermitian d
local notation "u" => embed B I
local notation "δ" => FiniteIsometries.diagonal B d
local notation "M" => FiniteIsometries.factors B d

local notation "U" => (LocalGroups.Box.level (standardBox B I d))
local notation "Γ" => lattice (FiniteIsometries.diagonal B d) (LocalGroups.Box.level (standardBox B I d))
open scoped Classical
variable (v : HeightOneSpectrum (𝓞 F))
local notation "K" => HeightOneSpectrum.adicCompletion F v
local notation "O" => HeightOneSpectrum.adicCompletionIntegers F v
local notation "f" => B.toLocal (algebraMap F (HeightOneSpectrum.adicCompletion F v))
local notation "Dᵥ" => B.completed v
local notation "Λ" => IntegralCoefficients.lattice B v
local notation "L" => FiniteIsometries.groups B d

def difference (g : U) (x : T → ℤ) (i : I) : Dᵥ :=
  ((M).model v (g.val v)).val (f ∘ u x) i - f (u x i)

theorem difference_ct (x : T → ℤ) (i : I) :
    Continuous (fun g : U => difference B I d v g x i) := by
  have c : Continuous (fun g : U => (g.val v : (L).G v)) :=
    ((continuous_apply v).comp RestrictedProduct.continuous_coe).comp continuous_subtype_val
  exact ((continuous_apply i).comp ((continuous_apply (f ∘ u x)).comp
    (((M).topology v).continuous.comp c))).sub continuous_const

theorem difference_mem (g : U) (x : T → ℤ) (i : I) :
    difference B I d v g x i ∈ Λ := by
  have a : f ∘ u x ∈ LocalIsometry.vectors I Λ :=
    (membership B I (u x)).mp ⟨x,rfl⟩ v
  have hv : g.val v ∈ FiniteIsometries.integral B d v := g.property v
  have b : ((M).model v (g.val v)).val (f ∘ u x) i ∈ Λ := hv.1 a i
  obtain ⟨a₀,a₁,a₂,a₃⟩ := a i
  obtain ⟨b₀,b₁,b₂,b₃⟩ := b
  exact ⟨sub_mem b₀ a₀,sub_mem b₁ a₁,sub_mem b₂ a₂,sub_mem b₃ a₃⟩

def column (n : ℕ+) (x : T → ℤ) (g : U) : Prop :=
  ∀ v : Pl, ∀ i, algebraMap F (v.adicCompletion F) (n.val:F)⁻¹ • difference B I d v g x i ∈
    IntegralCoefficients.lattice B v

theorem column_rational [CharZero D] (n : ℕ+) (x : T → ℤ) (g : Γ) :
    column B I d n x (Levels.atLevel δ (U).toSubgroup g) ↔
      ∃ y : T → ℤ, representation B I d g x - x = n.val • y := by
  rw [integer_column,membership]
  unfold column
  apply forall_congr'
  intro w
  apply forall_congr'
  intro i
  let j := algebraMap F (w.adicCompletion F)
  let h := B.toLocal j
  change integralCoefficients B w (j (n.val:F)⁻¹ •
    (((M).model w ((M).loc w g.val)).val (h ∘ u x) i - h (u x i))) ↔ _
  rw [IsometryFactors.loc_apply,localGroup,extendGroup_point]
  have e : (n.val : D)⁻¹ = algebraMap F D (n.val:F)⁻¹ := by rw [map_inv₀,map_natCast]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Function.comp_apply,e,map_mul,map_sub,
    local_scalar,Algebra.smul_def,h,j]

end
end ACSP.Arithmetic.IntegralRows
