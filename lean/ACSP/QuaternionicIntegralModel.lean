import ACSP.IntegralModelCoordinates
import ACSP.IntegralStabilizerAll

/-! # The rational matrices of the standard quaternionic isometry group

Use the integral basis of the number field in each of the four
quaternion coordinates. Integrality of the action and its inverse
is equivalent to preservation of the standard lattice at every place. -/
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

open Principal

def rationalRow (v : I → D) (a : T) : ℚ :=
  (integralBasis F).repr (B.vector.symm (v a.1) a.2.1) a.2.2

omit [Fintype I] [DecidableEq I] in
theorem rationalRow_injective : Function.Injective (rationalRow B I) := by
  intro x y h
  funext i
  apply B.vector.symm.injective
  funext k
  apply (integralBasis F).repr.injective
  exact Finsupp.ext fun j => congrFun h (i,k,j)

omit [Fintype I] [DecidableEq I] in
theorem rationalRow_embed (x : T → ℤ) : rationalRow B I (u x) = rationalValues x := by
  funext ⟨i,k,j⟩
  change (integralBasis F).repr (B.vector.symm (u x i) k) j = (x (i,k,j) : ℚ)
  rw [components]
  let a := (R).equivFun.symm (fun l => x (i,k,l))
  have h : (R).repr a j = x (i,k,j) :=
    congrFun ((R).equivFun.apply_symm_apply (fun l => x (i,k,l))) j
  exact (integralBasis_repr_apply F a j).trans (by rw [h,eq_intCast])

def rationalMatrix (g : (H).group) (a : Positions (T)) : ℚ :=
  rationalRow B I ((if a.1 then g⁻¹ else g).val (u (Pi.single a.2.2 1))) a.2.1

theorem matrix_agrees (g : Γ) :
    rationalMatrix B I d g.val = rationalValues (entries (representation B I d) g) := by
  funext ⟨b,i,j⟩
  cases b
  · change rationalRow B I (g.val.val (u (Pi.single j 1))) i =
      ((operator B I d g (Pi.single j 1) i : ℤ) : ℚ)
    rw [← operator_apply,rationalRow_embed]
    rfl
  change rationalRow B I ((g⁻¹).val.val (u (Pi.single j 1))) i =
      ((operator B I d g⁻¹ (Pi.single j 1) i : ℤ) : ℚ)
  rw [← operator_apply,rationalRow_embed]
  rfl

theorem integral_on_basis (g : (H).group)
    (h : ∀ i j : T, ∃ z : ℤ, rationalRow B I (g.val (u (Pi.single j 1))) i = z) :
    ∀ x, ∃ y, g.val (u x) = u y := by
  choose a ha using h
  have one (j : T) : g.val (u (Pi.single j 1)) = u (fun i => a i j) := by
    apply rationalRow_injective B I
    rw [rationalRow_embed]
    exact funext fun i => ha i j
  let f := (g.val.toLinearMap.toAddMonoidHom.toIntLinearMap).comp u
  let l := (Pi.basisFun ℤ (T)).constr ℤ (fun j i => a i j)
  have eq : f = (u).comp l := by
    apply (Pi.basisFun ℤ (T)).ext
    intro j
    rw [LinearMap.comp_apply,LinearMap.comp_apply,show l (Pi.basisFun ℤ (T) j) = (fun i => a i j) from
      Basis.constr_basis _ _ _ _,Pi.basisFun_apply]
    exact one j
  intro x
  exact ⟨l x,LinearMap.congr_fun eq x⟩

def standardModel : Principal.IntegralModel (Γ).subtype (representation B I d) where
  injective := (Γ).subtype_injective
  coords := rationalMatrix B I d
  agree := matrix_agrees B I d
  integral := by
    intro g h
    have a := integral_on_basis B I d g (fun i j => h (false,i,j))
    have b := integral_on_basis B I d g⁻¹ (fun i j => h (true,i,j))
    refine ⟨⟨g,?_⟩,rfl⟩
    intro v
    have inv := preserves_local B I d v g⁻¹ b
    rw [map_inv] at inv
    exact ⟨preserves_local B I d v g a,inv⟩

end
end ACSP.Arithmetic.IntegralRows
