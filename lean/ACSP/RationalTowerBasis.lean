import ACSP.RestrictionMatrixEntries

/-! # Matrices on a number field vector space viewed over the rationals -/
namespace ACSP.Arithmetic.Principal
open Module NumberField
open scoped Classical
noncomputable section
variable {F I W : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I]
    [AddCommGroup W] [Module F W] (b : Basis I F W)
local notation "J" => (Free.ChooseBasisIndex ℤ (𝓞 F) × I)
local notation "R" => integralBasis F

def rationalTower : W ≃+ (J → ℚ) where
  toFun x a := (R).equivFun (b.equivFun x a.2) a.1
  invFun y := b.equivFun.symm fun i => (R).equivFun.symm (fun k => y (k,i))
  left_inv x := by
    simp only [LinearEquiv.symm_apply_apply]
  right_inv y := by
    funext a
    simp only [LinearEquiv.apply_symm_apply]
  map_add' x y := by
    funext a
    simp

theorem rationalTower_axis (j : J) :
    (rationalTower b).symm (Pi.single j 1) = (R) j.1 • b j.2 := by
  apply (rationalTower b).injective
  rw [AddEquiv.apply_symm_apply]
  funext i
  change (Pi.single j 1 : J → ℚ) i = (R).equivFun (b.equivFun ((R) j.1 • b j.2) i.2) i.1
  rw [map_smul,Pi.smul_apply,Basis.equivFun_apply,Basis.equivFun_apply,Basis.repr_self]
  by_cases h : i.2 = j.2
  · rw [h,Finsupp.single_eq_same,smul_eq_mul,mul_one,Basis.repr_self]
    simp only [Pi.single_apply,Prod.ext_iff,h,and_true,Finsupp.single_apply,eq_comm]
  rw [Finsupp.single_eq_of_ne h,smul_zero,map_zero,Finsupp.zero_apply,Pi.single_eq_of_ne]
  exact fun e => h (congrArg Prod.snd e)

theorem rationalTower_entry (g : W ≃ₗ[F] W) (i j : J) :
    rationalTower b (g ((rationalTower b).symm (Pi.single j 1))) i =
    restrictedEntry (LinearMap.toMatrix b b g.toLinearMap) i j := by
  rw [rationalTower_axis,map_smul]
  change (R).equivFun (b.equivFun ((R) j.1 • g (b j.2)) i.2) i.1 = _
  rw [map_smul,Pi.smul_apply,smul_eq_mul,integralBasis_apply,
    restrictedEntry,LinearMap.toMatrix_apply]
  rfl

end
end ACSP.Arithmetic.Principal
