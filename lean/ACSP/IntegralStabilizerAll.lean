import ACSP.IntegralRowSpan

/-! # Equality of the integral isometry groups without hypotheses on the two parameters -/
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
local notation "locMap" => B.toLocal (algebraMap F (HeightOneSpectrum.adicCompletion F v))
local notation "Dᵥ" => B.completed v
local notation "Λ" => IntegralCoefficients.lattice B v
local notation "L" => FiniteIsometries.groups B d

local notation "C" => B.localModel (algebraMap F (HeightOneSpectrum.adicCompletion F v))

theorem preserves_local (g : (H).group) (h : ∀ x, ∃ y, g.val (u x) = u y) :
    Set.MapsTo ((M).model v ((M).loc v g)).val
      (LocalIsometry.vectors I Λ) (LocalIsometry.vectors I Λ) := by
  intro x hx j
  let a := ((M).model v ((M).loc v g)).val
  have sm (z : K) (y : I → Dᵥ) : a (z • y) = z • a y := by
    rw [← IsScalarTower.algebraMap_smul Dᵥ z y,map_smul,IsScalarTower.algebraMap_smul]
  have single (i : I) (k : Fin 4) : a (locMap ∘ unitRow B I i k) j ∈ Λ := by
    obtain ⟨y,hy⟩ := unitRow_integral B I i k
    unfold a
    rw [IsometryFactors.loc_apply,localGroup,extendGroup_point,hy]
    exact (membership B I _).mp (h y) v j
  change a x j ∈ Λ
  rw [expand_row B I v x,map_sum,Finset.sum_apply]
  apply Finset.sum_induction _ (· ∈ Λ) (fun x y hx hy => IntegralCoefficients.add B v x hx y hy)
    (LocalAlgebras.integral_zero v)
  intro i _
  rw [map_sum,Finset.sum_apply]
  apply Finset.sum_induction _ (· ∈ Λ) (fun x y hx hy => IntegralCoefficients.add B v x hx y hy)
    (LocalAlgebras.integral_zero v)
  intro k _
  rw [sm,Pi.smul_apply]
  have z := row_coefficients B v (x i) (hx i) k
  obtain ⟨a₀,a₁,a₂,a₃⟩ := single i k
  exact ⟨mul_mem z a₀,mul_mem z a₁,mul_mem z a₂,mul_mem z a₃⟩

theorem standard_lattice_all (t : I → (T → ℤ)) (ht : ∀ i, u (t i) = Pi.basisFun D I i) :
    Γ = (lift B d u t ht).range := by
  apply Subgroup.ext
  intro g
  rw [range_iff B d u t ht (faithful B I)]
  constructor
  · exact fun hg => ⟨integral_action B I d g hg,
      integral_action B I d g⁻¹ ((Γ).inv_mem hg)⟩
  rintro ⟨a,b⟩ w
  have inv := preserves_local B I d w g⁻¹ b
  rw [map_inv] at inv
  exact ⟨preserves_local B I d w g a,inv⟩

theorem generated_all (h : Group.FG (ShortCover.isometries (pairing B d u))) : Generated δ := by
  choose t ht using axes B I
  refine ⟨U,(standardBox B I d).level_compact,?_⟩
  rw [standard_lattice_all B I d t ht]
  exact Group.fg_of_surjective (f := (lift B d u t ht).rangeRestrict)
    (lift B d u t ht).rangeRestrict_surjective

end
end ACSP.Arithmetic.IntegralRows
