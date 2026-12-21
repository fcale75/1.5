import ACSP.IntegralColumnLattice
import ACSP.TraceColumnDual

/-! # The trace image of two integral columns is a stable lattice in the rational dual -/
namespace ACSP.TwoLines.LatticeAtTwo
open Module Matrix OddDivision Hecke
open scoped Matrix
noncomputable section
local notation "Z₂" => ℤ_[2]
local notation "Q₂" => ℚ_[2]

open LocalInertia
variable {G : Type} [Group G] {E : Type} [NormedField E] [NormedAlgebra ℚ_[2] E]
  [IsUltrametricDist E]
local notation "V" => Fin 2 → E

def rationalAction (r : G →* GL (Fin 2) E) : G →* Module.End Q₂ (V) where
  toFun g := (r g).val.mulVecLin.restrictScalars Q₂
  map_one' := by
    apply LinearMap.ext
    intro x
    change (r 1).val *ᵥ x = x
    rw [map_one,Units.val_one,one_mulVec]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    change (r (g*h)).val *ᵥ x = (r g).val *ᵥ ((r h).val *ᵥ x)
    rw [map_mul,Units.val_mul,mulVec_mulVec]

def contraAction {U : Type} [AddCommGroup U] [Module ℚ_[2] U]
    (s : G →* Module.End Q₂ U) : G →* Module.End Q₂ (Module.Dual Q₂ U) where
  toFun g := (s g⁻¹).dualMap
  map_one' := by rw [inv_one,map_one]; rfl
  map_mul' g h := by rw [_root_.mul_inv_rev,map_mul]; rfl

variable [FiniteDimensional ℚ_[2] E]
    [Module ℤ_[2] (Fin 2 → E)] [IsScalarTower ℤ_[2] ℚ_[2] (Fin 2 → E)]


def traceLattice (E : Type) [NormedField E] [NormedAlgebra ℚ_[2] E]
    [IsUltrametricDist E] [FiniteDimensional ℚ_[2] E]
    [Module ℤ_[2] (Fin 2 → E)] [IsScalarTower ℤ_[2] ℚ_[2] (Fin 2 → E)]
 :
    Submodule Z₂ (Module.Dual Q₂ (Fin 2 → E)) :=
  (integralColumns E).map ((columnDual Q₂ E).toLinearMap.restrictScalars Z₂)

theorem traceLattice_full : Submodule.IsLattice Q₂ (traceLattice E) :=
  image_lattice _ (integralColumns_lattice E) (columnDual Q₂ E)

def traceLatticeEquiv : (Fin 2 → order E) ≃+ traceLattice E :=
  (integralColumnsEquiv E).trans
    ((integralColumns E).equivMapOfInjective
      ((columnDual Q₂ E).toLinearMap.restrictScalars Z₂)
      (columnDual Q₂ E).injective).toAddEquiv

def primal (T : G →* GL (Fin 2) (order E)) : G →* GL (Fin 2) E :=
  dualTwo.comp ((GeneralLinearGroup.map (order E).subtype).comp T)

theorem traceLattice_action (T : G →* GL (Fin 2) (order E)) (g : G) (x : Fin 2 → order E) :
    (traceLatticeEquiv ((T g).val *ᵥ x)).val =
      contraAction (rationalAction (primal T)) g (traceLatticeEquiv x).val := by
  let A := GeneralLinearGroup.map (order E).subtype (T g)
  let y := fun i => (x i).val
  have eq : (fun i => ((T g).val *ᵥ x) i |>.val) = A.val *ᵥ y :=
    funext fun i => (order E).subtype.map_mulVec (T g).val x i
  apply LinearMap.ext
  intro z
  change columnDual Q₂ E (fun i => (((T g).val *ᵥ x) i).val) z =
    columnDual Q₂ E y ((primal T g⁻¹).val *ᵥ z)
  rw [eq,map_inv,← columnDual_action]
  change columnDual Q₂ E (A.val *ᵥ y) z =
    columnDual Q₂ E ((dualTwo (dualTwo A)).val *ᵥ y) z
  rw [dualTwo_twice]

end
end ACSP.TwoLines.LatticeAtTwo
