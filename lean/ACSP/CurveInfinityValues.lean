import ACSP.CurveChartSimple

/-! # The expressions x t² and y t³ both equal 1+w near infinity -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit LocalFrameMap RationalValue
noncomputable section
variable {k P : Type} [Field k] [Zero P] {X : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {M N L : X.Modules}
set_option maxHeartbeats 1800000

open scoped Classical
open HamiltonCurve
namespace OriginChart
variable [CharP k 2] {c : Points k → (Spec (CommRingCat.of k) ⟶ X)}
    {E : ℕ → X.Modules} (H : OriginChart p c (E 1)) (D : SectionPowers p c E)
    (hu : H.IsSection D.unit)


theorem pole_values (x y : k) {h : (HamiltonCurve.E k).toAffine.Nonsingular x y}
    (hy : origin (c (.some x y h)) ∈ H.B) :
    let v := value (c (.some x y h)) (H.inside hy)
    x * v H.t ^ 2 = v (1+H.w) ∧ y * v H.t ^ 3 = v (1+H.w) := by
  intro v
  have ew : v H.w * v (1+H.w) = v H.t ^ 3 := by rw [← map_mul,H.cubic,map_pow]
  obtain ⟨yw,xw⟩ := H.change x y h (H.inside hy)
  change y * v H.w = 1 at yw
  change x * v H.w = v H.t at xw
  have yv : y * v H.t ^ 3 = v (1+H.w) := by rw [← ew,← mul_assoc,yw,one_mul]
  refine ⟨?_,yv⟩
  have xy : x = y * v H.t := by rw [← xw,mul_left_comm,yw,mul_one]
  rw [xy,mul_assoc,← pow_succ',yv]

include hu in
theorem frame_value (z : Points k) (nz : z ≠ 0) (hz : origin (c z) ∈ H.B) :
    value (c z) (H.inside hz) H.t * D.read 1 z hz H.e = 1 := by
  have e := D.read_res 1 z (show H.B ≤ ⊤ from le_top) hz D.unit
  rw [hu.2,localSection,D.read_coeff,restrict_value,D.read_unit z nz] at e
  exact e

def nearSquare : Γ(E 2,H.B) :=
  X.presheaf.map (homOfLE H.inside).op (1+H.w) • (D.pair 1).mul H.B H.e H.e

def nearCube : Γ(E 3,H.B) :=
  X.presheaf.map (homOfLE H.inside).op (1+H.w) •
    (D.pair 2).mul H.B ((D.pair 1).mul H.B H.e H.e) H.e

include hu in
theorem read_square (x y : k) (h : (HamiltonCurve.E k).toAffine.Nonsingular x y)
    (hy : origin (c (.some x y h)) ∈ H.B) :
    D.read 2 (.some x y h) hy (H.nearSquare D) = x := by
  rw [nearSquare,D.read_coeff,restrict_value,D.read_pair (n := 1) (by decide),
    ← (H.pole_values x y hy).1,← pow_two,mul_assoc,← mul_pow,H.frame_value D hu _ (by simp),
    one_pow,mul_one]

include hu in
theorem read_cube (x y : k) (h : (HamiltonCurve.E k).toAffine.Nonsingular x y)
    (hy : origin (c (.some x y h)) ∈ H.B) :
    D.read 3 (.some x y h) hy (H.nearCube D) = y := by
  rw [nearCube,D.read_coeff,restrict_value,D.read_pair (n := 2) (by decide),
    D.read_pair (n := 1) (by decide),← (H.pole_values x y hy).2,← pow_two,
    ← pow_succ,mul_assoc,← mul_pow,H.frame_value D hu _ (by simp),one_pow,mul_one]

end OriginChart
end
end ACSP.Inversion.ProjectivePair.Cech
