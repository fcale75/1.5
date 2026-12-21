import ACSP.DescentClasses
import ACSP.BallSurjection

/-! # Computing singular H¹ by descent along the ball covering -/
namespace ACSP.Picard.Sim.Ball.Copies
open Singular DescentClasses
noncomputable section
variable {Γ I : Type} [Group Γ] {t : ℕ} [Fact t.Prime] [Finite I]
    {τ : Γ →* GroupAt ℚ_[t] I} {X k : Type} [MulAction Γ X] [Field k]
    {D : Type} [TopologicalSpace D] [ContractibleSpace D] [T2Space D]
    [LocallyCompactSpace D] [MulAction Γ D] [ContinuousConstSMul Γ D]
    [∀ n, ProperlyDiscontinuousSMul Γ (Copies τ X D n)]
    [∀ n, IsCancelSMul Γ (Copies τ X D n)]

def fromDescent (q : ℕ) : DescentClasses Γ (Labels τ X q) k →ₗ[k] H1 (Base τ X D q) k :=
  (changeFrame Γ (Labels τ X q) k).range.liftQ ((space (τ := τ) (X := X) (D := D) (q := q)).cover.classOf k) (by
    intro c hc
    exact ((space (τ := τ) (X := X) (D := D) (q := q)).cover.class_zero c).mpr ((DescentClasses.zero c).mp
      ((Submodule.Quotient.mk_eq_zero _).mpr hc)))

omit [Finite I] in
theorem fromDescent_cls (q : ℕ) (c : actionCycles Γ (Labels τ X q) k) :
    fromDescent (τ := τ) (X := X) (k := k) (D := D) q (cls Γ _ k c) = (space (τ := τ) (X := X) (D := D) (q := q)).cover.classOf k c := rfl

theorem fromDescent_bijective (q : ℕ) :
    Function.Bijective (fromDescent (τ := τ) (X := X) (D := D) (k := k) q) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨c,rfl⟩ := onto x
    exact (DescentClasses.zero c).mpr (((space (τ := τ) (X := X) (D := D) (q := q)).cover.class_zero c).mp hx)
  intro x
  obtain ⟨z,rfl⟩ := singular_surjective (τ := τ) (X := X) (D := D) (k := k) (q := q) x
  exact ⟨cls Γ _ k (Labels.fromLevel z),rfl⟩

def descentEquiv (q : ℕ) : DescentClasses Γ (Labels τ X q) k ≃ₗ[k] H1 (Base τ X D q) k :=
  LinearEquiv.ofBijective (fromDescent q) (fromDescent_bijective q)

theorem descent_natural {n q : ℕ} {a : GroupAt ℚ_[t] I} (h : Admits n q a)
    (x : DescentClasses Γ (Labels τ X q) k) :
    pullback h.proj k (descentEquiv (τ := τ) (X := X) (k := k) (D := D) q x) =
      descentEquiv (τ := τ) (X := X) (k := k) (D := D) n (DescentClasses.pull h.move k h.equivariant x) := by
  obtain ⟨c,rfl⟩ := onto x
  exact Components.natural (space (τ := τ) (X := X) (D := D) (q := q)).cover (space (τ := τ) (X := X) (D := D) (q := n)).cover h.proj h.lift (fun _ => rfl) h.lift_act
    c (DescentClasses.restrict h.move k h.equivariant c) (fun _ _ => rfl)

end
end ACSP.Picard.Sim.Ball.Copies
