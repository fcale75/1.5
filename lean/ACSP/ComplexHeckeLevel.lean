import ACSP.AdelicIntersectionLevel
import ACSP.SingularTransferNaturality
import ACSP.HeckePathAction
import ACSP.HeckeInverseCorrespondence

/-! # Complex uniformization at the two levels of a Hecke correspondence

The only compatibility requested is on points. The covering and
transfer statements follow from this description. -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular LocalLevel
noncomputable section
variable {I Γ R D k : Type} [Group Γ] [Group R] [TopologicalSpace D] [MulAction Γ D]
    [Field k] {t : ℕ} [Fact t.Prime] [Fintype I] {q : ℕ} {a : GroupAt ℚ_[t] I}
    (δ : Γ →* R) (τ : Γ →* GroupAt ℚ_[t] I) (U : Subgroup R)
local notation "G" => GroupAt ℚ_[t] I
local notation "P" q => LocalLevel.principal t I q
local notation "J" q:max a:max => LocalLevel.intersection q a
local notation "Y" q => Space δ τ U D (P q)
local notation "M" q:max a:max => Space δ τ U D (J q a)

structure ComplexLevel (δ : Γ →* R) (τ : Γ →* GroupAt ℚ_[t] I) (U : Subgroup R)
    (D : Type) [TopologicalSpace D] [MulAction Γ D] (q : ℕ) where
  base : Type
  middle : GroupAt ℚ_[t] I → Type
  [topBase : TopologicalSpace base]
  [topMiddle : ∀ a, TopologicalSpace (middle a)]
  left : ∀ a, C(middle a,base)
  right : ∀ a, C(middle a,base)
  identify : Space δ τ U D (LocalLevel.principal t I q) ≃ₜ base
  above : ∀ a, Space δ τ U D (intersection q a) ≃ₜ middle a
  left_point : ∀ a r g d, left a (above a (point r g d)) = identify (point r g d)
  right_point : ∀ a r g d, right a (above a (point r g d)) = identify (point r (g*a) d)

def analyticQuotient (D : Type) [TopologicalSpace D] [MulAction Γ D] (q : ℕ) :
    ComplexLevel δ τ U D q where
  base := Space δ τ U D (P q)
  middle a := Space δ τ U D (J q a)
  left a := project (LocalLevel.refine (left_leg q a))
  right a := project (right_leg q a)
  identify := Homeomorph.refl _
  above _ := Homeomorph.refl _
  left_point a r g d := by
    change point (δ := δ) (τ := τ) (U := U) (V := P q) r (g*1) d = point r g d
    rw [mul_one]
  right_point _ _ _ _ := rfl

variable {δ : Γ →* R} {τ : Γ →* GroupAt ℚ_[t] I} {U : Subgroup R}
namespace ComplexLevel
attribute [local instance] ComplexLevel.topBase ComplexLevel.topMiddle
variable (T : ComplexLevel δ τ U D q)
variable [MulAction Γ (R ⧸ U)] (act : ∀ γ r, γ • (QuotientGroup.mk r : R ⧸ U) =
    QuotientGroup.mk (δ γ * r))
local notation "B" => Base τ (R ⧸ U) D q
local notation "A" => Correspondence.Middle τ (R ⧸ U) D q

def baseChart : (B) ≃ₜ T.base := (principalHomeo δ τ U act q).trans T.identify

def upperChart (a : G) : (A a) ≃ₜ T.middle a :=
  (middleHomeo δ τ U act q a).trans (T.above a)

theorem left_chart (a : G) (w : A a) :
    T.left a (T.upperChart act a w) = T.baseChart act (Correspondence.first q a w) := by
  change T.left a (T.above a (middleHomeo δ τ U act q a w)) =
    T.identify (principalHomeo δ τ U act q (Correspondence.leg (LocalLevel.refine (left_leg q a)) w))
  rw [← project_middle]
  obtain ⟨r,g,d,h⟩ := point_rep (middleHomeo δ τ U act q a w)
  rw [h,T.left_point,project_point,mul_one]

theorem right_chart (a : G) (w : A a) :
    T.right a (T.upperChart act a w) = T.baseChart act (Correspondence.second q a w) := by
  change T.right a (T.above a (middleHomeo δ τ U act q a w)) =
    T.identify (principalHomeo δ τ U act q (Correspondence.leg (right_leg q a) w))
  rw [← project_middle]
  obtain ⟨r,g,d,h⟩ := point_rep (middleHomeo δ τ U act q a w)
  rw [h,T.right_point,project_point]

variable [T2Space D] [LocallyCompactSpace D] [ContinuousConstSMul Γ D]
    [ProperlyDiscontinuousSMul Γ (Copies τ (R ⧸ U) D q)]
    [IsCancelSMul Γ (Copies τ (R ⧸ U) D q)]

theorem finite_first (a : G) :
    FiniteCover (Correspondence.first (τ := τ) (X := R ⧸ U) (D := D) q a) :=
  ⟨Correspondence.first_covering a,fun y => (Correspondence.first_degree a y).1⟩

include act in
theorem finite_left (a : G) : FiniteCover (T.left a) :=
  FiniteCover.transport _ _ (T.left_chart act a) (finite_first a)

include act in
theorem finite_right (a : G) : FiniteCover (T.right a) :=
  FiniteCover.transport _ _ (T.right_chart act a)
    ⟨Correspondence.second_covering a,fun y => (Correspondence.second_degree a y).1⟩

def operatorAt (k : Type) [Field k] (a : G) (h : FiniteCover (T.left a)) :
    Module.End k (H1 T.base k) := (h.trace k).comp (pullback (T.right a) k)

theorem intertwine (a : G) (h : FiniteCover (T.left a)) (x : H1 T.base k) :
    Correspondence.pushPull (τ := τ) (D := D) (X := R ⧸ U) (k := k) (q := q) a (pullEquiv (T.baseChart act) k x) =
      pullEquiv (T.baseChart act) k (T.operatorAt k a h x) := by
  have eq := FiniteCover.correspondence_natural _ _ (T.left_chart act a)
    (finite_first a) h (T.right_chart act a) x
  refine Eq.trans ?_ eq
  obtain ⟨c,hc⟩ := (Singular.boundary (B) k).range.mkQ_surjective (pullEquiv (T.baseChart act) k x)
  rw [← hc]
  rfl

end ComplexLevel
end
end ACSP.Picard.Sim.Ball.DoubleCosets
