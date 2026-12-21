import ACSP.RootInvariants
import ACSP.GeometricContinuousRoots
import ACSP.TorusInertiaCriterion

/-! # The surface vanishing hypothesis using just characters of the split torus -/
namespace ACSP.Picard.Sim
open LocalInertia CategoryTheory
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime]

open scoped Classical
local notation "T" => Torus ℚ_[t] I
local notation "W" => weil t

/-- Take both orders for each pair at every factor. -/
def pairCohomologyZero (φ : (W) →* Torus k I) : Prop :=
  let : TopologicalSpace k := ⊥
  let : DiscreteTopology k := ⟨rfl⟩
  ∀ i r j, r ≠ j → ∀ n : ℕ, Limits.IsZero (continuousCohomology n
    (Wild.rootModule (constituent φ i r / constituent φ i j)))

theorem roots_iff_pairs [Infinite k] (φ : (W) →* Torus k I) :
    rootCohomologyZero φ ↔ pairCohomologyZero φ := by
  have eq (i : I) (r j : Fin 3) :
      (ratio i r j).comp φ = constituent φ i r / constituent φ i j :=
    MonoidHom.ext fun _ => rfl
  constructor
  · intro h i r j ne
    rw [← eq]
    exact h _ (ratio_dualRoot i ne)
  · intro h α root
    obtain ⟨i,r,j,ne,rfl⟩ := dualRoot_ratio root
    rw [eq]
    exact h i r j ne

namespace Ball.DoubleCosets
variable {H R : Type} [Group H] [TopologicalSpace H] [Group R] [TopologicalSpace R]
    {ℓ : ℕ} [Fact ℓ.Prime] [Fintype I] [Infinite k]
    [Algebra (ZMod ℓ) k] [Algebra.IsAlgebraic (ZMod ℓ) k]

/-- At sufficiently small level away from t, localize degree one at the
parameter of a smooth character nontrivial on integral units. The only
other test is vanishing of continuous cohomology for its coordinate ratios. -/
theorem PrimeCohomology.vanishing_iff_pairs (A : PrimeCohomology H ℓ)
    (e : H ≃ₜ* R × GroupAt ℚ_[t] I) (C : ParabolicCenter t I k) :
    A.vanishing e C ↔
      ∃ V : OpenSubgroup R, ∀ U : OpenSubgroup R, U ≤ V → ∀ cp : IsCompact (U : Set R),
        ∀ η : (T) →* kˣ, IsLocallyConstant η →
        (∃ x, integralTorus x ∧ η x ≠ 1) → pairCohomologyZero (torusParameter η) →
          ((A.localTower e U cp).extend k).zeroAt C (torusParameter η) := by
  rw [A.vanishing_iff_continuous]
  refine exists_congr fun V => forall_congr' fun U => forall_congr' fun _ =>
    forall_congr' fun cp => ?_
  constructor
  · intro h η lc ram pairs
    have roots := (roots_iff_pairs _).mpr pairs
    exact h η lc roots.regular roots ((toral_inertia_iff η).mpr ram)
  · intro h η lc _ roots ram
    exact h η lc ((toral_inertia_iff η).mp ram) ((roots_iff_pairs _).mp roots)

end Ball.DoubleCosets

end
end ACSP.Picard.Sim
