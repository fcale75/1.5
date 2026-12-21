import ACSP.BallSimplexLifts
import ACSP.HeckeCoverDegree

/-! # The two maps from the intersection level

The local coordinate of a point upstairs belongs to G/(K ∩ aKa⁻¹).
Its two images are gK and gaK. -/
namespace ACSP.Picard.Sim.Ball
open Singular Labels CosetInduction Filter LocalLevel PullSystem.Descent
noncomputable section
variable {Γ I X D k : Type} [Group Γ] [MulAction Γ X] [TopologicalSpace D]
    [MulAction Γ D] [Field k] {t : ℕ} [Fact t.Prime] {τ : Γ →* GroupAt ℚ_[t] I}
    {q : ℕ} [Fintype I]
local notation "G" => GroupAt ℚ_[t] I
local notation "K" => fullLevel t I q
variable {a : GroupAt ℚ_[t] I}
open Copies
set_option maxHeartbeats 1100000

namespace Correspondence
variable {Z : Type} [TopologicalSpace Z]

structure Mark (τ : Γ →* GroupAt ℚ_[t] I) (X : Type) (q : ℕ) (a : G) where
  away : X
  localCoset : (G) ⧸ (LocalLevel.intersection q a).group

instance : TopologicalSpace (Mark τ X q a) := ⊥
instance : DiscreteTopology (Mark τ X q a) := ⟨rfl⟩

instance : MulAction Γ (Mark τ X q a) where
  smul γ b := ⟨γ • b.away,τ γ • b.localCoset⟩
  one_smul b := by
    change (⟨(1:Γ) • b.away,τ 1 • b.localCoset⟩ : Mark τ X q a) = b
    rw [map_one,one_smul,one_smul]
  mul_smul γ δ b := by
    change (⟨(γ*δ) • b.away,τ (γ*δ) • b.localCoset⟩ : Mark τ X q a) =
      ⟨γ • δ • b.away,τ γ • τ δ • b.localCoset⟩
    rw [map_mul,mul_smul,mul_smul]

instance : ContinuousConstSMul Γ (Mark τ X q a) :=
  ⟨fun _ => continuous_of_discreteTopology⟩

abbrev Middle (τ : Γ →* GroupAt ℚ_[t] I) (X D : Type) [MulAction Γ X] [MulAction Γ D] (q : ℕ) (a : G) :=
  Quotient (MulAction.orbitRel Γ (Mark τ X q a × D))

local notation "E" => Mark τ X q a × D
local notation "Y" => Base τ X D q
local notation "W" => Middle τ X D q a

def mark (τ : Γ →* G) (q : ℕ) (a : G) (x : X) (g : G) : Mark τ X q a :=
  ⟨x,QuotientGroup.mk g⟩

omit [MulAction Γ X] in
theorem mark_rep (b : Mark τ X q a) : ∃ x g, b = mark τ q a x g := by
  obtain ⟨x,z⟩ := b
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective z
  exact ⟨x,g,rfl⟩

variable {b : GroupAt ℚ_[t] I} (h : (intersection q a).allows (LocalLevel.principal t I q) b)

def projectLabel (h : (intersection q a).allows (LocalLevel.principal t I q) b)
    (w : Mark τ X q a) : Labels τ X q :=
  ⟨w.away,Quotient.lift (fun g : G => (QuotientGroup.mk (g*b) : (G) ⧸ K)) (by
    intro g u eq
    apply QuotientGroup.eq.mpr
    simpa only [mul_inv_rev,mul_assoc] using! h (g⁻¹*u) (QuotientGroup.leftRel_apply.mp eq))
      w.localCoset⟩

def project (h : (intersection q a).allows (LocalLevel.principal t I q) b) : C(E,Copies τ X D q) :=
  ⟨fun w => (projectLabel h w.1,w.2),
    ((continuous_of_discreteTopology (f := projectLabel (τ := τ) (X := X) h)).comp
      continuous_fst).prodMk continuous_snd⟩

theorem project_act (γ : Γ) (w : E) :
    project h (γ • w) = γ • project h w := by
  obtain ⟨l,d⟩ := w
  obtain ⟨x,g,rfl⟩ := mark_rep l
  change (atPoint τ q (γ • x) (τ γ*g*b),γ • d) = (atPoint τ q (γ • x) (τ γ*(g*b)),γ • d)
  rw [mul_assoc]

def leg (h : (intersection q a).allows (LocalLevel.principal t I q) b) : C(W,Y) := by
  let f : (E) → (Y) := fun e => Quotient.mk _ (project h e)
  have compat : ∀ x y, (MulAction.orbitRel Γ _) x y → f x = f y := by
    intro x y he
    obtain ⟨γ,rfl⟩ := MulAction.orbitRel_apply.mp he
    exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨γ,(project_act h γ y).symm⟩)
  exact ⟨Quotient.lift f compat,continuous_quot_lift compat
    (continuous_quotient_mk'.comp (project h).continuous)⟩

def first (q : ℕ) (a : G) : C(Middle τ X D q a,Base τ X D q) :=
  leg (LocalLevel.refine (left_leg q a))

def second (q : ℕ) (a : G) : C(Middle τ X D q a,Base τ X D q) := leg (right_leg q a)

def upstairs (τ : Γ →* G) (q : ℕ) (a : G) (x : X) (g : G) (p : C(Z,D)) :
    C(Z,Middle τ X D q a) :=
  ⟨fun z => Quotient.mk _ (mark τ q a x g,p z),
    continuous_quotient_mk'.comp (continuous_const.prodMk p.continuous)⟩

theorem first_upstairs (x : X) (g : G) (p : C(Z,D)) :
    (first q a).comp (upstairs τ q a x g p) = simplex τ q x g p := by
  change simplex τ q x (g*1) p = _
  rw [mul_one]

theorem second_upstairs (x : X) (g : G) (p : C(Z,D)) :
    (second q a).comp (upstairs τ q a x g p) = simplex τ q x (g*a) p := rfl

variable [T2Space D] [LocallyCompactSpace D] [ContinuousConstSMul Γ D]
    [ProperlyDiscontinuousSMul Γ (Copies τ X D q)] [IsCancelSMul Γ (Copies τ X D q)]

theorem middle_cover :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel Γ (E))) Γ := by
  let h := LocalLevel.refine (left_leg q a)
  let f : C(E,Copies τ X D q) := project h
  have : ProperlyDiscontinuousSMul Γ (E) := by
    constructor
    intro U V cp cv
    apply (finite_disjoint_inter_image (Γ := Γ) (cp.image f.continuous) (cv.image f.continuous)).subset
    rintro γ ⟨y,⟨x,hx,rfl⟩,hy⟩
    exact ⟨f (γ • x),⟨f x,⟨x,hx,rfl⟩,(project_act h γ x).symm⟩,_,hy,rfl⟩
  have : IsCancelSMul Γ (E) := by
    apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
    intro γ x e
    exact isCancelSMul_iff_eq_one_of_smul_eq.mp (by infer_instance) γ (f x)
      ((project_act h γ x).symm.trans (congrArg f e))
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

theorem exists_upstairs [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z]
    (s : C(Z,W)) : ∃ x g, ∃ p : C(Z,D), s = upstairs τ q a x g p := by
  let z := Classical.arbitrary Z
  obtain ⟨w,hw⟩ := Quotient.exists_rep (s z)
  obtain ⟨v,⟨_,hv⟩,_⟩ := middle_cover.isCoveringMap.existsUnique_continuousMap_lifts s z w hw
  have lc : IsLocallyConstant (fun i => (v i).1) :=
    (IsLocallyConstant.iff_continuous _).mpr (continuous_fst.comp v.continuous)
  obtain ⟨x,g,hg⟩ := mark_rep (v z).1
  refine ⟨x,g,⟨fun i => (v i).2,continuous_snd.comp v.continuous⟩,ContinuousMap.ext fun i => ?_⟩
  apply (congrFun hv i).symm.trans
  exact congrArg (Quotient.mk (MulAction.orbitRel Γ _))
    (Prod.ext ((lc.apply_eq_of_preconnectedSpace i z).trans hg) rfl)

end Correspondence
end
end ACSP.Picard.Sim.Ball
