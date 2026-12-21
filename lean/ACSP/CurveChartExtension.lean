import ACSP.CurveInfinityValues

/-! # Gluing sections of the square and cube from the coordinate charts -/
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


variable [AlgebraicGeometry.IsReduced X] [JacobsonSpace X]

theorem extend_coordinate (n : ℕ) (f : k → k → k) (a : Γ(X,H.A))
    (ha : ∀ x y h, value (c (.some x y h)) (H.on x y h) a = f x y)
    (s : Sections p (E n) ⊤) (hs : ∀ z, z ≠ 0 → D.atPoint n z s = 1)
    (b : Γ(E n,H.B)) (hb : ∀ x y h, ∀ hy : origin (c (.some x y h)) ∈ H.B,
      D.read n (.some x y h) hy b = f x y) :
    ∃ z : Sections p (E n) ⊤, ∀ x y h, D.atPoint n (.some x y h) z = f x y := by
  let g : Points k → k
    | .zero => D.read n 0 H.near b
    | .some x y _ => f x y
  suffices ∃ z : Sections p (E n) ⊤, ∀ x, D.atPoint n x z = g x by
    obtain ⟨z,hz⟩ := this
    exact ⟨z,fun x y h => hz (.some x y h)⟩
  apply D.realize
  intro x
  cases x with
  | zero =>
    refine ⟨H.B,H.near,b,fun y hy => ?_⟩
    cases y with
    | zero => rfl
    | some x y h => exact hb x y h hy
  | some x y h =>
    refine ⟨H.A,H.on x y h,a • LocalFrameMap.res (E n) le_top s,fun q hq => ?_⟩
    cases q with
    | zero => exact (H.off hq).elim
    | some x y e =>
      rw [D.read_coeff,D.read_res,ha]
      exact (congrArg (f x y * ·) (hs (.some x y e) (by simp))).trans (mul_one _)

include hu in
theorem coordinate_sections :
    ∃ (a : Sections p (E 2) ⊤) (b : Sections p (E 3) ⊤),
      (∀ x y h, D.atPoint 2 (.some x y h) a = x) ∧
      (∀ x y h, D.atPoint 3 (.some x y h) b = y) := by
  let u₂ := (D.pair 1).mul ⊤ D.unit D.unit
  let u₃ := (D.pair 2).mul ⊤ u₂ D.unit
  have two (x : Points k) (hx : x ≠ 0) : D.atPoint 2 x u₂ = 1 := by
    refine (D.read_pair (n := 1) (by decide) x (U := ⊤) trivial D.unit D.unit).trans ?_
    rw [D.read_unit x hx,one_mul]
  have three (x : Points k) (hx : x ≠ 0) : D.atPoint 3 x u₃ = 1 := by
    refine (D.read_pair (n := 2) (by decide) x (U := ⊤) trivial u₂ D.unit).trans ?_
    rw [D.read_unit x hx,mul_one]
    exact two x hx
  obtain ⟨a,ha⟩ := H.extend_coordinate D 2 (fun x _ => x) H.xCoord
    (fun x y h => (H.affine x y h).1) u₂ two (H.nearSquare D) (H.read_square D hu)
  obtain ⟨b,hb⟩ := H.extend_coordinate D 3 (fun _ y => y) H.yCoord
    (fun x y h => (H.affine x y h).2) u₃ three (H.nearCube D) (H.read_cube D hu)
  exact ⟨a,b,ha,hb⟩

end OriginChart
end
end ACSP.Inversion.ProjectivePair.Cech
