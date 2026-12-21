import ACSP.BallSimplexLifts

/-! # A Hecke function acts on singular cochains

Changing the lift changes the label by a rational translate and
a member of the level. The latter permutes the summation set. -/
namespace ACSP.Picard.Sim.Ball
open Singular Labels CosetInduction Filter
noncomputable section
variable {Γ I X D k : Type} [Group Γ] [MulAction Γ X] [TopologicalSpace D]
    [MulAction Γ D] [Field k] {t : ℕ} [Fact t.Prime] {τ : Γ →* GroupAt ℚ_[t] I}
    {q n : ℕ}
local notation "G" => GroupAt ℚ_[t] I
local notation "K" => fullLevel t I q

namespace Copies
variable {Z : Type} [TopologicalSpace Z]

variable (f : HeckeFunction (fullLevel t I q) k)

def translateSum (c : C(Z,Base τ X D q) → k) (x : X) (g : G) (p : C(Z,D)) : k :=
  ∑ i : f.weights.support, f.weights i.val • c (simplex τ q x (g*i.val.out) p)

theorem translate_weight {u : G} (hu : u ∈ K) (i : (G) ⧸ K) :
    f.weights (u • i) = f.weights i := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective i
  exact f.left a hu

def moveSupport {u : G} (hu : u ∈ K) (i : f.weights.support) : f.weights.support :=
  ⟨u • i.val, Finsupp.mem_support_iff.mpr (by
    rw [translate_weight f hu]; exact Finsupp.mem_support_iff.mp i.property)⟩

theorem moveSupport_bijective {u : G} (hu : u ∈ K) :
    Function.Bijective (moveSupport f hu) := by
  apply Finite.injective_iff_bijective.mp
  intro i j h
  apply Subtype.ext
  exact (MulAction.injective u) (congrArg Subtype.val h)

theorem shift_simplex {x y : X} {g h u : G} {p r : C(Z,D)}
    (γ : Γ) (hu : u ∈ K) (ex : x = γ • y) (eg : g = τ γ * h * u)
    (ep : ∀ z, p z = γ • r z) (i : f.weights.support) :
    simplex τ q x (g*i.val.out) p =
      simplex τ q y (h*(moveSupport f hu i).val.out) r := by
  let j := moveSupport f hu i
  have same : (QuotientGroup.mk j.val.out : (G) ⧸ K) = QuotientGroup.mk (u*i.val.out) := by
    rw [QuotientGroup.out_eq']
    exact congrArg (fun z : (G) ⧸ K => u • z) (QuotientGroup.out_eq' i.val).symm
  have cos : (QuotientGroup.mk (τ γ * (h*j.val.out)) : (G) ⧸ K) =
      QuotientGroup.mk (g*i.val.out) := by
    rw [eg,← mul_assoc,mul_assoc (τ γ * h) u]
    exact congrArg (fun z : (G) ⧸ K => (τ γ * h) • z) same
  apply ContinuousMap.ext
  intro z
  apply Quotient.sound
  apply MulAction.orbitRel_apply.mpr
  refine ⟨γ,Prod.ext ?_ (ep z).symm⟩
  change (⟨γ • y,QuotientGroup.mk (τ γ * (h*j.val.out))⟩ : Labels τ X q) =
    ⟨x,QuotientGroup.mk (g*i.val.out)⟩
  rw [cos,ex]


variable [T2Space D] [LocallyCompactSpace D] [ContinuousConstSMul Γ D]
    [ProperlyDiscontinuousSMul Γ (Copies τ X D q)] [IsCancelSMul Γ (Copies τ X D q)]

theorem translateSum_eq [ConnectedSpace Z] (c : C(Z,Base τ X D q) → k)
    {x y : X} {g h : G} {p r : C(Z,D)}
    (e : simplex τ q x g p = simplex τ q y h r) :
    translateSum f c x g p = translateSum f c y h r := by
  obtain ⟨γ,u,hu,ex,eg,ep⟩ := simplex_change e
  apply Fintype.sum_equiv (Equiv.ofBijective _ (moveSupport_bijective f hu))
  intro i
  have eq : f.weights (moveSupport f hu i).val = f.weights i.val :=
    translate_weight f hu _
  rw [shift_simplex f γ hu ex eg ep i,← eq]
  rfl

variable [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z]

def transform (c : C(Z,Base τ X D q) → k) (s : C(Z,Base τ X D q)) : k :=
  let x := (exists_simplex s).choose
  let g := (exists_simplex s).choose_spec.choose
  let p := (exists_simplex s).choose_spec.choose_spec.choose
  translateSum f c x g p

theorem transform_simplex (c : C(Z,Base τ X D q) → k) (x : X) (g : G) (p : C(Z,D)) :
    transform f c (simplex τ q x g p) = translateSum f c x g p :=
  translateSum_eq f c (exists_simplex (simplex τ q x g p)).choose_spec.choose_spec.choose_spec.symm

end Copies
end
end ACSP.Picard.Sim.Ball
