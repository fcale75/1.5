import ACSP.HeckeMiddleQuotient
import ACSP.HeckePushPull

/-! # Exactly one lift for every coset in KaK/K

The first projection fixes the path downstairs. Freeness at level K
ensures that distinct cosets still give distinct lifts after taking
the rational quotient. -/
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
local notation "E" => Mark τ X q a × D
local notation "Y" => Base τ X D q
local notation "W" => Middle τ X D q a
local notation "dc" => DoubleCoset.mk (fullLevel t I q) (fullLevel t I q) a
local notation "S" => Finsupp.support (HeckeFunction.weights (doubleOperator (k := k) q (dc)))

theorem has_multiplier (i : S) :
    ∃ u : K, (QuotientGroup.mk (u.val*a) : (G) ⧸ K) = i.val := by
  obtain ⟨u,hu,v,hv,e⟩ := DoubleCoset.eq.mp (LevelTrace.support_class q a i)
  refine ⟨⟨u,hu⟩,?_⟩
  change QuotientGroup.mk (u*a) = i.val
  have h := QuotientGroup.out_eq' i.val
  rw [e,QuotientGroup.mk_mul_of_mem _ hv] at h
  exact h

def multiplier (i : S) : K := (has_multiplier i).choose

theorem multiplier_eq (i : S) :
    (QuotientGroup.mk ((multiplier i).val*a) : (G) ⧸ K) = i.val :=
  (has_multiplier i).choose_spec

omit [Fintype I] in
theorem simplex_mul (x : X) (g : G) (p : C(Z,D)) (u : K) :
    simplex τ q x (g*u.val) p = simplex τ q x g p := by
  apply ContinuousMap.ext
  intro z
  exact congrArg (Quotient.mk (MulAction.orbitRel Γ _))
    (Prod.ext (congrArg (fun l => (⟨x,l⟩ : Labels τ X q))
      (QuotientGroup.mk_mul_of_mem g u.property)) rfl)

abbrev Lifts (q : ℕ) (a : G) (s : C(Z,Base τ X D q)) :=
  {l : C(Z,Middle τ X D q a) // (first q a).comp l = s}

def liftSimplex (x : X) (g : G) (p : C(Z,D)) (i : S) :
    Lifts q a (simplex τ q x g p) :=
  ⟨upstairs τ q a x (g*(multiplier i).val) p,by rw [first_upstairs,simplex_mul]⟩

theorem target (x : X) (g : G) (p : C(Z,D)) (i : S) :
    (second q a).comp (liftSimplex (τ := τ) x g p i).val =
    simplex τ q x (g*i.val.out) p := by
  change (second q a).comp (upstairs τ q a x (g*(multiplier i).val) p) = _
  rw [second_upstairs,mul_assoc]
  have eq := (multiplier_eq i).trans (QuotientGroup.out_eq' i.val).symm
  apply ContinuousMap.ext
  intro z
  exact congrArg (Quotient.mk (MulAction.orbitRel Γ _))
    (Prod.ext (congrArg (fun l => (⟨x,l⟩ : Labels τ X q))
      (congrArg (fun l : (G) ⧸ K => g • l) eq)) rfl)

omit [MulAction Γ X] in
theorem upstairs_eq (x : X) (g : G) (u v : K) :
    mark τ q a x (g*u.val) = mark τ q a x (g*v.val) ↔
    (QuotientGroup.mk (u.val*a) : (G) ⧸ K) = QuotientGroup.mk (v.val*a) := by
  rw [← intersection_equiv]
  have eq : (g*u.val)⁻¹*(g*v.val) = u.val⁻¹*v.val := by
    rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  constructor
  · intro h
    have h' := QuotientGroup.eq.mp (congrArg Mark.localCoset h)
    change (g*u.val)⁻¹*(g*v.val) ∈ (intersection q a).group at h'
    rw [eq] at h'
    exact h'
  intro h
  apply congrArg (fun l => (⟨x,l⟩ : Mark τ X q a))
  exact QuotientGroup.eq.mpr (eq.symm ▸ (show u.val⁻¹*v.val ∈ (intersection q a).group from h))

variable [IsCancelSMul Γ (Copies τ X D q)]
theorem lifts_injective [Nonempty Z] (x : X) (g : G) (p : C(Z,D)) :
    Function.Injective (liftSimplex (τ := τ) (q := q) (a := a) (k := k) x g p) := by
  intro i j h
  let z := Classical.arbitrary Z
  obtain ⟨γ,e⟩ := MulAction.orbitRel_apply.mp (Quotient.exact
    (DFunLike.congr_fun (congrArg Subtype.val h) z))
  let b : Copies τ X D q := (atPoint τ q x g,p z)
  have fix (u : K) :
      project (LocalLevel.refine (left_leg q a)) (mark τ q a x (g*u.val),p z) = b := by
    change (atPoint τ q x (g*u.val*1),p z) = b
    rw [mul_one]
    exact Prod.ext (congrArg (fun l => (⟨x,l⟩ : Labels τ X q))
      (QuotientGroup.mk_mul_of_mem g u.property)) rfl
  have he : γ • (mark τ q a x (g*(multiplier j).val),p z) =
      (mark τ q a x (g*(multiplier i).val),p z) := e
  have acts := congrArg (project (LocalLevel.refine (left_leg q a))) he
  rw [project_act,fix,fix] at acts
  have idγ := isCancelSMul_iff_eq_one_of_smul_eq.mp (by infer_instance) γ b acts
  rw [idγ,one_smul] at he
  apply Subtype.ext
  rw [← multiplier_eq i,← multiplier_eq j]
  exact (upstairs_eq x g _ _ (τ := τ)).mp (congrArg Prod.fst he.symm)

variable [T2Space D] [LocallyCompactSpace D] [ContinuousConstSMul Γ D]
    [ProperlyDiscontinuousSMul Γ (Copies τ X D q)]
    [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z]

theorem lifts_surjective (x : X) (g : G) (p : C(Z,D)) :
    Function.Surjective (liftSimplex (τ := τ) (q := q) (a := a) (k := k) x g p) := by
  rintro ⟨s,hs⟩
  obtain ⟨y,h,r,rfl⟩ := exists_upstairs s
  rw [first_upstairs] at hs
  obtain ⟨γ,u,hu,ex,eg,ep⟩ := simplex_change hs.symm
  let v : K := ⟨u⁻¹,(K).inv_mem hu⟩
  let i : S := ⟨QuotientGroup.mk (v.val*a),
    (double_support _ _ _).mpr (DoubleCoset.eq.mpr
      ⟨v.val⁻¹,(K).inv_mem v.property,1,(K).one_mem,by simp⟩)⟩
  have label := (upstairs_eq (τ := τ) (a := a) x g (multiplier i) v).mpr (multiplier_eq i)
  have mul : g*v.val = τ γ*h := by
    change g*u⁻¹ = _
    rw [eg,mul_inv_cancel_right]
  rw [mul,ex] at label
  refine ⟨i,Subtype.ext (ContinuousMap.ext fun z => ?_)⟩
  apply Quotient.sound
  apply MulAction.orbitRel_apply.mpr
  refine ⟨γ,Prod.ext ?_ (ep z).symm⟩
  change mark τ q a (γ • y) (τ γ*h) = mark τ q a x (g*(multiplier i).val)
  rw [ex,label]

def liftEquiv (x : X) (g : G) (p : C(Z,D)) :
    ↥(S) ≃ Lifts q a (simplex τ q x g p) :=
  Equiv.ofBijective (liftSimplex x g p) ⟨lifts_injective x g p,lifts_surjective x g p⟩

theorem lift_count (s : C(Z,Y)) :
    Finite (Lifts q a s) ∧
    Nat.card (Lifts q a s) = (intersection q a).group.relIndex (K) := by
  obtain ⟨x,g,p,rfl⟩ := exists_simplex s
  let e := liftEquiv (τ := τ) (q := q) (a := a) (k := ℚ) x g p
  refine ⟨Finite.of_equiv _ e,?_⟩
  rw [Nat.card_congr e.symm,Nat.card_eq_fintype_card,intersection_degree]

def transfer (q : ℕ) (a : G) (c : C(Z,Middle τ X D q a) → k) (s : C(Z,Base τ X D q)) : k :=
  ∑ᶠ u : Lifts q a s, c u.val

theorem transfer_simplex (c : C(Z,W) → k) (x : X) (g : G) (p : C(Z,D)) :
    transfer q a c (simplex τ q x g p) =
      ∑ i : S, c (upstairs τ q a x (g*(multiplier i).val) p) := by
  let e := liftEquiv (τ := τ) (q := q) (a := a) (k := k) x g p
  let _ := Fintype.ofEquiv _ e
  rw [transfer,finsum_eq_sum_of_fintype]
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

end Correspondence
end
end ACSP.Picard.Sim.Ball
