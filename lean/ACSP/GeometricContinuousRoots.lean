import ACSP.WeilRootCohomology
import ACSP.ArtinTowerVanishing
import ACSP.FiniteToralImage

/-! # The precise localized vanishing assertion on the geometric tower

Over an algebraic extension of the prime field the image of each smooth
toral parameter is automatically finite. The cohomological genericity
test uses continuous cohomology in all degrees, with discrete coefficients.
Inertia on the right is the usual Galois inertia group. -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open LocalInertia
noncomputable section
variable {H R I k : Type} [Group H] [TopologicalSpace H]
    [Group R] [TopologicalSpace R]
    {ℓ t : ℕ} [Fact ℓ.Prime] [Fact t.Prime] [Fintype I]
    [Field k] [Algebra (ZMod ℓ) k] [Algebra.IsAlgebraic (ZMod ℓ) k]

theorem PrimeCohomology.vanishing_iff_continuous (A : PrimeCohomology H ℓ)
    (e : H ≃ₜ* R × GroupAt ℚ_[t] I) (C : ParabolicCenter t I k) :
    A.vanishing e C ↔
      ∃ W : OpenSubgroup R, ∀ U : OpenSubgroup R, U ≤ W → ∀ cp : IsCompact (U : Set R),
        ∀ η : Torus ℚ_[t] I →* kˣ, IsLocallyConstant η → RegularCharacter η →
        rootCohomologyZero (torusParameter η) →
        (∃ g : inertia ℚ_[t], toralImage η ⟨(g.val,1),at_zero g.property⟩ ≠ 1) →
          ((A.localTower e U cp).extend k).zeroAt C (torusParameter η) := by
  unfold vanishing
  refine exists_congr fun W => forall_congr' fun U => forall_congr' fun _ =>
    forall_congr' fun cp => ?_
  constructor
  · rintro van η lc reg roots ⟨g,hg⟩
    exact van η ((generic_iff_continuous η).mpr ⟨lc,reg,roots⟩) (toral_semisimple η)
      (finite_toral_image (ZMod ℓ) lc) ⟨_,rfl,hg⟩
  · rintro van η gen _ _ ⟨w,hw,ne⟩
    obtain ⟨lc,reg,roots⟩ := (generic_iff_continuous η).mp gen
    have hi : w.val.1 ∈ inertia ℚ_[t] :=
      (degree_zero _).mp (by rw [← hw]; exact w.property)
    refine van η lc reg roots ⟨⟨_,hi⟩,?_⟩
    have eq : (⟨(w.val.1,1),at_zero hi⟩ : weil t) = w := Subtype.ext (Prod.ext rfl hw.symm)
    exact (congrArg (toralImage η) eq).trans_ne ne

end
end ACSP.Picard.Sim.Ball.DoubleCosets
