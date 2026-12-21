import ACSP.LineSectionPowers

/-! # Multiplication by a section of the square

Write the section locally as a times the square of a frame.
Multiplication by the frame twice, followed by multiplication by a,
has the prescribed values and hence glues. -/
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

variable [AlgebraicGeometry.IsReduced X] [JacobsonSpace X]

theorem realize (n : ℕ) (f : P → k)
    (loc : ∀ x, ∃ W : X.Opens, origin (r x) ∈ W ∧ ∃ s : Sections p (E n) W,
      ∀ y (hy : origin (r y) ∈ W), D.read n y hy s = f y) :
    ∃ s : Sections p (E n) ⊤, ∀ x, D.read n x (U := ⊤) trivial s = f x := by
  have rep : (D.basis n).Represented (fun x => f x / (D.scale n x).val) := by
    intro x
    obtain ⟨W,h,s,hs⟩ := loc x
    refine ⟨W,h,s,fun y hy => (eq_div_iff (Units.ne_zero _)).mpr ?_⟩
    rw [mul_comm]
    exact hs y hy
  obtain ⟨s,hs⟩ := (D.basis n).glue _ rep
  refine ⟨s,fun x => ?_⟩
  change (D.scale n x).val * (D.basis n).ev x (U := ⊤) trivial s = f x
  rw [hs,mul_div_cancel₀ _ (Units.ne_zero _)]

theorem multiply_square (n : ℕ) (pos : 0 < n) (s : Sections p (E n) ⊤)
    (z : Sections p (E 2) ⊤) :
    ∃ t : Sections p (E (n+2)) ⊤, ∀ x, D.read (n+2) x (U := ⊤) trivial t =
      D.read n x (U := ⊤) trivial s * D.read 2 x (U := ⊤) trivial z := by
  apply D.realize
  intro x
  let W := ((D.basis 1).frame x).dom
  let t := ((D.basis 1).frame x).t
  have fr : LocalFrameMap.FrameOn (E 2) W ((D.pair 1).mul W t t) :=
    PointFrames.product_frame (D.pair 1) ((D.basis 1).frame x).frame ((D.basis 1).frame x).frame
  obtain ⟨a,ha⟩ := (fr W le_rfl).2 (LocalFrameMap.res _ le_top z)
  change a • (E 2).presheaf.map (𝟙 (Opposite.op W)) ((D.pair 1).mul W t t) =
    LocalFrameMap.res _ le_top z at ha
  rw [(E 2).presheaf.map_id] at ha
  change a • (D.pair 1).mul W t t = LocalFrameMap.res _ le_top z at ha
  refine ⟨W,((D.basis 1).frame x).mem,a • (D.pair (n+1)).mul W
    ((D.pair n).mul W (LocalFrameMap.res _ le_top s) t) t,fun y hy => ?_⟩
  rw [← D.read_res 2 y (show W ≤ ⊤ from le_top) hy z,← ha,D.read_coeff,D.read_coeff,
    D.read_pair (n := n+1) (by omega),D.read_pair pos,D.read_res,D.read_pair (n := 1) (by decide)]
  ac_rfl

end SectionPowers
end
end ACSP.Inversion.ProjectivePair.Cech
