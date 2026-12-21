import ACSP.IntegerColumnTopology

/-! # Separation by the reductions of the integral basis vectors -/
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

def testSet (n : ℕ+) : Set U := ⋂ j : T, {g : U | column B I d n (Pi.single j 1) g}

theorem testSet_clopen (n : ℕ+) : IsClopen (testSet B I d n) :=
  isClopen_iInter_of_finite (fun j => column_clopen B I d n (Pi.single j 1))

theorem testSet_one (n : ℕ+) : (1 : U) ∈ testSet B I d n := by
  apply Set.mem_iInter.mpr
  intro j w i
  have e : ((M).model w ((1 : U).val w)) = 1 := map_one _
  rw [difference,e]
  change _ • (_ - _) ∈ _
  rw [show (1 : (completedForm B d w).group).val
    (B.toLocal (algebraMap F (w.adicCompletion F)) ∘ u (Pi.single j 1)) i =
    B.toLocal (algebraMap F (w.adicCompletion F)) (u (Pi.single j 1) i) by rfl,
    sub_self,smul_zero]
  exact LocalAlgebras.integral_zero w

theorem fixed_column (g : U) (h : ∀ n, g ∈ testSet B I d n) (x : T → ℤ) :
    ((M).model v (g.val v)).val (f ∘ u x) = f ∘ u x := by
  let l : (T → ℤ) →ₗ[ℤ] (I → Dᵥ) := AddMonoidHom.toIntLinearMap {
    toFun := fun z => f ∘ u z
    map_zero' := by funext i; simp
    map_add' := by intro a b; funext i; simp }
  let a := ((M).model v (g.val v)).val.toLinearMap.toAddMonoidHom.toIntLinearMap
  have eq : a.comp l = l := by
    apply (Pi.basisFun ℤ T).ext
    intro j
    rw [Pi.basisFun_apply]
    funext i
    exact sub_eq_zero.mp (difference_zero B I d v g (Pi.single j 1)
      (fun n => Set.mem_iInter.mp (h n) j) i)
  exact LinearMap.congr_fun eq x

theorem tests_separate (g : U) : (∀ n, g ∈ testSet B I d n) ↔ g = 1 := by
  refine ⟨fun h => ?_,fun e n => e.symm ▸ testSet_one B I d n⟩
  apply Subtype.ext
  apply RestrictedProduct.ext
  intro w
  apply ((M).model w).injective
  change (M).model w (g.val w) = (M).model w 1
  rw [map_one]
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply (Pi.basisFun (B.completed w) I).ext
  intro i
  obtain ⟨z,hz⟩ := axes B I i
  rw [← basis_map (B.toLocal (algebraMap F (w.adicCompletion F))) i,← hz]
  exact fixed_column B I d w g h z

end
end ACSP.Arithmetic.IntegralRows
