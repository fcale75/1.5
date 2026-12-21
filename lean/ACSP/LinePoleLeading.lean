import ACSP.LineDegreeOneKernel

/-! # Subtracting a section with prescribed value at infinity -/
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

abbrev atPoint (n : ℕ) (x : P) := D.read n x (U := ⊤) trivial

theorem cancel_value {n : ℕ} (s w : Sections p (E n) ⊤) (ne : D.atPoint n 0 w ≠ 0) :
    ∃ a : k, D.atPoint n 0 (s - a • w) = 0 := by
  refine ⟨D.atPoint n 0 s / D.atPoint n 0 w,?_⟩
  rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ ne,sub_self]

variable [AlgebraicGeometry.IsIntegral X] [JacobsonSpace X]
    (simple : (D.basis 1).DividesAtZero D.unit)

include simple in
theorem lower_pole {n : ℕ} (pos : 0 < n) (s w : Sections p (E (n+1)) ⊤)
    (ne : D.atPoint (n+1) 0 w ≠ 0) :
    ∃ (a : k) (t : Sections p (E n) ⊤), ∀ x, x ≠ 0 →
      D.atPoint (n+1) x s = a * D.atPoint (n+1) x w + D.atPoint n x t := by
  obtain ⟨a,ha⟩ := D.cancel_value s w ne
  obtain ⟨t,ht⟩ := (PointFrames.divide_global (D.basis n) (D.basis 1) (D.basis (n+1))
    (D.pair n) D.unit D.zero simple _).mp ((D.read_zero _ _ _ _).mp ha)
  refine ⟨a,t,fun x hx => ?_⟩
  have eq : D.atPoint (n+1) x (s - a • w) = D.atPoint n x t := by
    rw [← ht]
    exact D.read_step n pos x hx t
  rw [map_sub,map_smul,smul_eq_mul] at eq
  exact (sub_eq_iff_eq_add'.mp eq)

include simple in
theorem affine_linear [UniversallyClosed p] (s v : Sections p (E 1) ⊤)
    (ne : D.atPoint 1 0 v ≠ 0) :
    ∃ b c : k, ∀ x, x ≠ 0 → D.atPoint 1 x s = b * D.atPoint 1 x v + c := by
  obtain ⟨b,hb⟩ := D.cancel_value s v ne
  obtain ⟨c,hc⟩ := D.vanishing_multiple simple _ hb
  refine ⟨b,c,fun x hx => ?_⟩
  have eq := congrArg (D.atPoint 1 x) hc
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    show D.atPoint 1 x D.unit = 1 from D.read_unit x hx,mul_one] at eq
  exact sub_eq_iff_eq_add'.mp eq

end SectionPowers
end
end ACSP.Inversion.ProjectivePair.Cech
