import ACSP.CurveDivisorData
import ACSP.CurveDegreeOne

/-! # Recovering the pole filtration from the divisor and x,y -/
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
namespace OriginDivisor
variable [CharP k 2] {c : Points k → (Spec (CommRingCat.of k) ⟶ X)}
    (H : OriginDivisor p c E) (B : ∀ n, PointFrames p c (E n))
    (T : ∀ n, TensorPairing (E n) (E 1) (E (n+1)))


theorem data [IsAlgClosed k] [AlgebraicGeometry.IsIntegral X] [JacobsonSpace X]
    [UniversallyClosed p] : (H.system B T).WeierstrassData := by
  let D := H.system B T
  obtain ⟨a,b,ab⟩ := H.affine (T 1) (T 2)
  let u₂ := (T 1).mul ⊤ H.u H.u
  let u₃ := (T 2).mul ⊤ u₂ H.u
  have two (x : Points k) (hx : x ≠ 0) : D.read 2 x (U := ⊤) trivial u₂ = 1 := by
    refine (D.read_pair (n := 1) (by decide) x (U := ⊤) trivial D.unit D.unit).trans ?_
    rw [D.read_unit x hx,one_mul]
  have three (x : Points k) (hx : x ≠ 0) : D.read 3 x (U := ⊤) trivial u₃ = 1 := by
    refine (D.read_pair (n := 2) (by decide) x (U := ⊤) trivial u₂ D.unit).trans ?_
    rw [two x hx,D.read_unit x hx,one_mul]
  have simple : (D.basis 1).DividesAtZero D.unit := by
    intro W h s van
    exact H.simple W h s (fun gen => ((B 1).ev_ne 0 h s).mpr gen van)
  have hx : ∀ x y h, D.atPoint 2 (.some x y h) a = x :=
    fun x y h => H.coordinate B T 2 _ a u₂ x (ab x y h).1 (two _ (by simp))
  have hy : ∀ x y h, D.atPoint 3 (.some x y h) b = y :=
    fun x y h => H.coordinate B T 3 _ b u₃ y (ab x y h).2 (three _ (by simp))
  exact ⟨simple,D.span_from_xy simple a b hx hy,⟨a,hx⟩,⟨b,hy⟩⟩

end OriginDivisor
end
end ACSP.Inversion.ProjectivePair.Cech
