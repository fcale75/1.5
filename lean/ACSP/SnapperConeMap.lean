import ACSP.SnapperConeExact

namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion.ProjectivePair.Cech
noncomputable section
set_option maxHeartbeats 1600000
variable {X : Scheme.{0}} {M N L : X.Modules}

variable {A B C D : Row X} (u : RowMap A B) (w : RowMap C D)
    (a : RowMap A C) (b : RowMap B D)
    (sq : ∀ i, u.f i ≫ b.f i = a.f i ≫ w.f i)

set_option backward.isDefEq.respectTransparency false

def RowMap.onCone : ∀ i, u.cone.M i ⟶ w.cone.M i
  | 0 => b.f 0
  | i+1 => biprod.map (b.f (i+1)) (a.f i)

include sq in
theorem RowMap.natural (i : ℕ) :
    u.onCone w a b (i+1) ≫ w.cone.d i = u.cone.d i ≫ u.onCone w a b i := by
  cases i with
  | zero => simp only [RowMap.cone,RowMap.differential,comp_zero,zero_comp]
  | succ i =>
    simp only [RowMap.onCone,RowMap.cone,RowMap.differential,RowMap.term]
    apply biprod.hom_ext
    · simp only [Category.assoc,biprod.lift_fst,biprod.map_fst,Preadditive.comp_add,
        Preadditive.add_comp,biprod.map_fst_assoc,biprod.map_snd_assoc,biprod.lift_fst_assoc,
        b.comm,sq]
    · simp only [Category.assoc,biprod.lift_snd,biprod.map_snd,Preadditive.comp_neg,
        Preadditive.neg_comp,biprod.map_snd_assoc,biprod.lift_snd_assoc,a.comm]

def RowMap.mapCone (sq : ∀ i, u.f i ≫ b.f i = a.f i ≫ w.f i) :
    RowMap u.cone w.cone where
  f := u.onCone w a b
  comm := u.natural w a b sq

end
end ACSP.Polarization.Snapper
