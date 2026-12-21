import ACSP.IntegralModelCoordinates
import ACSP.KernelComparison

/-! # Transferring the two conclusions on profinite abelianizations -/
namespace ACSP.Arithmetic.Principal
open Kernel
noncomputable section
variable {G Γ T : Type} [Group G] [Group Γ] [Fintype T] [DecidableEq T]
    {i : Γ →* G} {A : Γ →* Module.End ℤ (T → ℤ)} (X : IntegralModel i A)

/-- The order-two conclusion for all integral matrix models of the
same rational group with polynomial changes of coordinates. -/
def ModelOrderTwo : Prop :=
  ∀ {Δ S : Type} [Group Δ] [Fintype S] [DecidableEq S]
    {j : Δ →* G} {B : Δ →* Module.End ℤ (S → ℤ)} (Y : IntegralModel j B),
    polynomialIn X Y → polynomialIn Y X →
    Nonempty (Ab (projection B).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (projection B).ker)

omit [Fintype T] in
theorem polynomial_self : polynomialIn X X :=
  ⟨MvPolynomial.X,fun _ _ => (MvPolynomial.eval_X _).symm⟩

theorem model_order_two_iff :
    ModelOrderTwo X ↔ Nonempty (Ab (projection A).ker ≃ₜ+ ZMod 2) := by
  constructor
  · exact fun h => (h X (polynomial_self X) (polynomial_self X)).1
  rintro ⟨e⟩ Δ S _ _ _ j B Y h k
  let a := (abEquiv (X.kernel_equiv Y h k).some).symm.trans e
  exact ⟨⟨a⟩,Finite.of_injective a a.injective⟩

def ModelInfinite : Prop :=
  ∀ {Δ S : Type} [Group Δ] [Fintype S] [DecidableEq S]
    {j : Δ →* G} {B : Δ →* Module.End ℤ (S → ℤ)} (Y : IntegralModel j B),
    polynomialIn X Y → polynomialIn Y X →
    Infinite (Ab (projection B).ker) ∧ Infinite (projection B).ker

theorem model_infinite_iff : ModelInfinite X ↔ Infinite (Ab (projection A).ker) := by
  constructor
  · exact fun h => (h X (polynomial_self X) (polynomial_self X)).1
  intro inf Δ S _ _ _ j B Y h k
  let a := abEquiv (X.kernel_equiv Y h k).some
  have : Infinite (Ab (projection B).ker) := Infinite.of_injective a a.injective
  have : Infinite (TopologicalAbelianization (projection B).ker) := this
  exact ⟨this,Infinite.of_surjective (q (projection B).ker) onto⟩

end
end ACSP.Arithmetic.Principal
