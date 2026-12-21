import ACSP.LinePowerFiltration
import ACSP.DeckCurveCoordinates

/-! # The divisor at infinity and the two affine coordinates

All conditions on sections are in degrees at most three. The coordinate
equalities are equalities in the line at a point, independent of its basis. -/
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

open HamiltonCurve

structure OriginDivisor (p : X ⟶ Spec (CommRingCat.of k)) [CharP k 2]
    (c : Points k → (Spec (CommRingCat.of k) ⟶ X)) (E : ℕ → X.Modules) where
  u : Sections p (E 1) ⊤
  van : ¬ GeneratesNear (E 1) (origin (c 0)) u
  away : ∀ x, x ≠ 0 → GeneratesNear (E 1) (origin (c x)) u
  simple : ∀ (U : X.Opens), origin (c 0) ∈ U → ∀ s : Γ(E 1,U),
    ¬ GeneratesNear (E 1) (origin (c 0)) s →
    ∃ V : X.Opens, ∃ i : V ≤ U, origin (c 0) ∈ V ∧ ∃ a : Γ(X,V),
      LocalFrameMap.res (E 1) i s = a • LocalFrameMap.res (E 1) le_top u
  affine : ∀ (T : TensorPairing (E 1) (E 1) (E 2)) (S : TensorPairing (E 2) (E 1) (E 3)),
    let u₂ := T.mul ⊤ u u
    let u₃ := S.mul ⊤ u₂ u
    ∃ (a : Sections p (E 2) ⊤) (b : Sections p (E 3) ⊤), ∀ x y h,
      ¬ GeneratesNear (E 2) (origin (c (.some x y h))) (a - x • (show Sections p (E 2) ⊤ from u₂)) ∧
      ¬ GeneratesNear (E 3) (origin (c (.some x y h))) (b - y • (show Sections p (E 3) ⊤ from u₃))

namespace OriginDivisor
variable [CharP k 2] {c : Points k → (Spec (CommRingCat.of k) ⟶ X)}
    (H : OriginDivisor p c E) (B : ∀ n, PointFrames p c (E n))
    (T : ∀ n, TensorPairing (E n) (E 1) (E (n+1)))

def system : SectionPowers p c E where
  basis := B
  pair := T
  unit := H.u
  zero := ⟨by
    by_contra ne
    exact H.van (((B 1).ev_ne 0 (U := ⊤) trivial _).mp ne),
    fun x hx => ((B 1).ev_ne x (U := ⊤) trivial _).mpr (H.away x hx)⟩

theorem value (n : ℕ) (x : Points k) (s : Sections p (E n) ⊤)
    (van : ¬ GeneratesNear (E n) (origin (c x)) s) :
    (H.system B T).read n x (U := ⊤) trivial s = 0 := by
  apply ((H.system B T).read_zero _ _ _ _).mpr
  by_contra ne
  exact van (((B n).ev_ne x (U := ⊤) trivial _).mp ne)

theorem coordinate (n : ℕ) (x : Points k) (s t : Sections p (E n) ⊤) (a : k)
    (van : ¬ GeneratesNear (E n) (origin (c x)) (s - a • t))
    (one : (H.system B T).read n x (U := ⊤) trivial t = 1) :
    (H.system B T).read n x (U := ⊤) trivial s = a := by
  have eq := H.value B T n x _ van
  rw [map_sub,map_smul,one,smul_eq_mul,mul_one,sub_eq_zero] at eq
  exact eq

end OriginDivisor
end
end ACSP.Inversion.ProjectivePair.Cech
