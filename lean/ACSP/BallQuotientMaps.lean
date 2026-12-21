import ACSP.BallQuotients

/-!
# Maps between the quotients

The lift fixes the point of the symmetric space. On the labels it
is right translation. It commutes with the rational left action.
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

namespace Admits
def lift (h : Admits n q a) : C(Copies τ X D n,Copies τ X D q) :=
  ⟨fun e => (h.move e.1,e.2),
    ((continuous_of_discreteTopology (f := h.move (τ := τ) (X := X))).comp continuous_fst).prodMk continuous_snd⟩

theorem lift_act (h : Admits n q a) (γ : Γ) (e : Copies τ X D n) :
    h.lift (γ • e) = γ • h.lift e := Prod.ext (h.equivariant γ e.1) rfl

def proj (h : Admits n q a) : C(Base τ X D n, Base τ X D q) := by
  let f : Copies τ X D n → Base τ X D q := fun e => Quotient.mk _ (h.lift e)
  have compat : ∀ x y, (MulAction.orbitRel Γ _) x y → f x = f y := by
    intro x y he
    obtain ⟨γ,rfl⟩ := MulAction.orbitRel_apply.mp he
    exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨γ,(h.lift_act γ y).symm⟩)
  exact ⟨Quotient.lift f compat,continuous_quot_lift compat
    (continuous_quotient_mk'.comp h.lift.continuous)⟩

theorem proj_point (h : Admits n q a) (z : X) (g : G) (d : D) :
    h.proj (Quotient.mk (MulAction.orbitRel Γ _) (atPoint τ n z g,d)) =
      Quotient.mk (MulAction.orbitRel Γ _) (atPoint τ q z (g*a),d) := rfl

omit [TopologicalSpace D] in
theorem every_base (y : Base τ X D q) :
    ∃ x g d, y = Quotient.mk (MulAction.orbitRel Γ _) (atPoint τ q x g,d) := by
  obtain ⟨⟨z,d⟩,rfl⟩ := Quotient.exists_rep y
  obtain ⟨x,g,rfl⟩ := every z
  exact ⟨x,g,d,rfl⟩

theorem proj_comp (h : Admits n q a) (j : Admits m n b) :
    (h.proj (τ := τ) (X := X) (D := D)).comp j.proj = (h.comp j).proj := by
  apply ContinuousMap.ext
  intro y
  obtain ⟨x,g,d,rfl⟩ := every_base y
  rw [ContinuousMap.comp_apply,proj_point,proj_point,proj_point,mul_assoc]

theorem proj_fix (h : Admits q q a) (ha : a ∈ fullLevel t I q) :
    (h.proj (τ := τ) (X := X) (D := D)) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro y
  obtain ⟨x,g,d,rfl⟩ := every_base y
  rw [proj_point,ContinuousMap.id_apply]
  exact congrArg (fun u => Quotient.mk (MulAction.orbitRel Γ _)
    ((⟨x,u⟩ : Labels τ X q),d)) (QuotientGroup.mk_mul_of_mem g ha)

variable [PathConnectedSpace D] [T2Space D] [LocallyCompactSpace D] [ContinuousConstSMul Γ D]
    [∀ l, ProperlyDiscontinuousSMul Γ (Copies τ X D l)]
    [∀ l, IsCancelSMul Γ (Copies τ X D l)]

def levelMap (h : Admits n q a) :
    LevelMap (Copies.space (D := D) (τ := τ) (X := X) (q := n)) (Copies.space (D := D) (q := q)) a where
  f := h.proj
  lift := h.lift
  comm := fun _ => rfl
  act := h.lift_act
  move := fun _ _ _ e => congrArg h.move e

end Admits
end
end ACSP.Picard.Sim.Ball
