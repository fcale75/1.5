import ACSP.SnapperEulerSum
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion.ProjectivePair.Cech
noncomputable section
set_option maxHeartbeats 1600000
variable {X : Scheme.{0}} {M N L : X.Modules}


structure RowMap (A B : Row X) where
  f : ∀ i, A.M i ⟶ B.M i
  comm : ∀ i, f (i+1) ≫ B.d i = A.d i ≫ f i

variable {A B : Row X} (u : RowMap A B)

def RowMap.term (_u : RowMap A B) : ℕ → X.Modules
  | 0 => B.M 0
  | i+1 => B.M (i+1) ⊞ A.M i

def RowMap.differential : ∀ i, u.term (i+1) ⟶ u.term i
  | 0 => 0
  | i+1 => biprod.lift (biprod.fst ≫ B.d (i+1) + biprod.snd ≫ u.f (i+1))
      (-(biprod.snd ≫ A.d i))

set_option backward.isDefEq.respectTransparency false in
theorem RowMap.square (i : ℕ) : u.differential (i+1) ≫ u.differential i = 0 := by
  cases i with
  | zero => exact comp_zero
  | succ i =>
    simp only [RowMap.differential, RowMap.term]
    apply biprod.hom_ext
    · simp only [Category.assoc,biprod.lift_fst,
        Preadditive.comp_add,Preadditive.add_comp,Preadditive.neg_comp,
        biprod.lift_fst_assoc,biprod.lift_snd_assoc,B.comp,u.comm,comp_zero,zero_comp,
        zero_add,add_neg_cancel]
    · simp only [Category.assoc,biprod.lift_snd,Preadditive.comp_neg,Preadditive.neg_comp,
        biprod.lift_snd_assoc,A.comp,comp_zero,neg_zero,zero_comp]

def RowMap.cone : Row X where
  M := u.term
  d := u.differential
  zero := B.zero
  comp := u.square

end
end ACSP.Polarization.Snapper
