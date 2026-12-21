import ACSP.LabelMaps

/-!
# Quotients of a disjoint union of copies of a path connected space

The first coordinate records the two cosets. At any principal level
the quotient is taken by the diagonal action of the rational group.
-/
namespace ACSP.Picard.Sim.Ball
open Singular
noncomputable section
variable {Γ I : Type} [Group Γ] {t : ℕ} [Fact t.Prime] {τ : Γ →* GroupAt ℚ_[t] I}
    {X k : Type} [MulAction Γ X] [Field k] {q : ℕ}
local notation "G" => GroupAt ℚ_[t] I
open Labels Topology Filter
variable {m n : ℕ} {a b : GroupAt ℚ_[t] I}
variable {D : Type} [TopologicalSpace D] [MulAction Γ D]

instance : TopologicalSpace (Labels τ X q) := ⊥
instance : DiscreteTopology (Labels τ X q) := ⟨rfl⟩
instance : ContinuousConstSMul Γ (Labels τ X q) :=
  ⟨fun _ => continuous_of_discreteTopology⟩

abbrev Copies (τ : Γ →* G) (X D : Type) (q : ℕ) := Labels τ X q × D

abbrev Base (τ : Γ →* G) (X D : Type) [MulAction Γ X] [MulAction Γ D] (q : ℕ) :=
  Quotient (MulAction.orbitRel Γ (Copies τ X D q))

namespace Copies

omit [MulAction Γ D] [MulAction Γ X] in
theorem connected [PathConnectedSpace D] (x y : Copies τ X D q) :
    x.1 = y.1 ↔ Joined x y := by
  constructor
  · rintro e
    exact Joined.prod (e ▸ Joined.refl x.1) (PathConnectedSpace.joined _ _)
  rintro ⟨p⟩
  have lc : IsLocallyConstant (fun i => (p i).1) :=
    (IsLocallyConstant.iff_continuous _).mpr (continuous_fst.comp p.continuous)
  simpa only [p.source,p.target] using lc.apply_eq_of_preconnectedSpace 0 1

theorem stabilizer_order [ProperlyDiscontinuousSMul Γ (Copies τ X D q)]
    (γ : Γ) (e : Copies τ X D q) (h : γ • e = e) : IsOfFinOrder γ := by
  let H := MulAction.stabilizer Γ e
  have : Finite H := (ProperlyDiscontinuousSMul.finite_stabilizer (Γ := Γ) e).to_subtype
  obtain ⟨m,hm,eq⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (⟨γ,h⟩ : H))
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,congrArg H.subtype eq⟩

def space [PathConnectedSpace D] [T2Space D] [LocallyCompactSpace D]
    [ContinuousConstSMul Γ D] [ProperlyDiscontinuousSMul Γ (Copies τ X D q)]
    [IsCancelSMul Γ (Copies τ X D q)] : SpaceAt τ X q where
  E := Copies τ X D q
  Y := Base τ X D q
  cover := {
    p := Quotient.mk (MulAction.orbitRel Γ _)
    quotient := isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    label := Prod.fst
    onto := fun x => ⟨(x,Classical.arbitrary D),rfl⟩
    act := fun _ _ => rfl
    component := connected }

end Copies
end
end ACSP.Picard.Sim.Ball
