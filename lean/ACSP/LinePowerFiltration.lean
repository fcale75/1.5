import ACSP.LineSquareProduct
import ACSP.CurveCoordinateSections

/-! # The filtration by order of pole from a simple zero and the two coordinates -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit LocalFrameMap RationalValue
noncomputable section
variable {k P : Type} [Field k] [Zero P] {X : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {M N L : X.Modules}
set_option maxHeartbeats 1800000

open scoped Classical
variable {E : ℕ → X.Modules}

namespace SectionPowers
variable (D : SectionPowers p r E)

def step (n : ℕ) : Sections p (E n) ⊤ →ₗ[k] Sections p (E (n+1)) ⊤ where
  toFun s := (D.pair n).mul ⊤ s D.unit
  map_add' s t := by rw [map_add,LinearMap.add_apply]
  map_smul' a s := by
    change (D.pair n).mul ⊤ (scalars p ⊤ a • s) D.unit =
      scalars p ⊤ a • (D.pair n).mul ⊤ s D.unit
    rw [map_smul,LinearMap.smul_apply]

theorem read_step (n : ℕ) (pos : 0 < n) (x : P) (ne : x ≠ 0) (s : Sections p (E n) ⊤) :
    D.read (n+1) x (U := ⊤) trivial (D.step n s) = D.read n x (U := ⊤) trivial s :=
  (D.read_pair pos x (U := ⊤) trivial s D.unit).trans (by rw [D.read_unit x ne,mul_one])

end SectionPowers

open HamiltonCurve
namespace SectionPowers
variable [CharP k 2] {c : Points k → (Spec (CommRingCat.of k) ⟶ X)}
    (D : SectionPowers p c E)

/-- Data in degrees one through three, plus the local condition at the origin. -/
structure WeierstrassData : Prop where
  simple : (D.basis 1).DividesAtZero D.unit
  span : ∀ s : Sections p (E 1) ⊤, ∃ a : k, s = a • D.unit
  abscissa : ∃ s : Sections p (E 2) ⊤, ∀ x y h, D.read 2 (.some x y h) (U := ⊤) trivial s = x
  ordinate : ∃ s : Sections p (E 3) ⊤, ∀ x y h, D.read 3 (.some x y h) (U := ⊤) trivial s = y

variable [AlgebraicGeometry.IsReduced X] [JacobsonSpace X] (H : D.WeierstrassData)

def filtration (H : D.WeierstrassData) :
    Pole.CoordinateSections k (fun n => Sections p (E n) ⊤) where
  val n x := D.read n x (U := ⊤) trivial
  unit := D.unit
  unit_value := D.read_unit
  unit_zero := (D.read_zero 1 0 _ _).mpr D.zero.1
  span := H.span
  pad := D.step
  regular := D.read_step
  kernel n _ s := (D.read_zero _ _ _ _).trans
    (PointFrames.divide_global (D.basis n) (D.basis 1) (D.basis (n+1)) (D.pair n)
      D.unit D.zero H.simple s)
  abscissa := H.abscissa
  ordinate := H.ordinate
  multiplyX := by
    intro n hn s
    obtain ⟨z,hz⟩ := H.abscissa
    obtain ⟨t,ht⟩ := D.multiply_square n (by omega) s z
    exact ⟨t,fun x y h => (ht (.some x y h)).trans (by rw [hz])⟩

theorem filtration_zero (n : ℕ) (x : Points k) (s : Sections p (E n) ⊤) :
    (D.filtration H).val n x s = 0 ↔ ¬ GeneratesNear (E n) (origin (c x)) s :=
  (D.read_zero n x (U := ⊤) trivial s).trans
    (not_not.symm.trans (not_congr ((D.basis n).ev_ne x (U := ⊤) trivial s)))

end SectionPowers
end
end ACSP.Inversion.ProjectivePair.Cech
