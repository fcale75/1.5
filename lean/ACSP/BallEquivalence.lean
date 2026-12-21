import ACSP.BallTranslation

/-!
# Reindexing both the rational group and its set of cosets

An equivalence intertwining the two actions gives a pullback on
cocycles. The inverse equivalence detects coboundaries. The change of
local coordinates is by left multiplication, so right translations commute.
-/
namespace ACSP.Picard.Sim.Ball
open Frequency
noncomputable section

variable {Γ Γ' X X' G k : Type} [Group Γ] [Group Γ'] [MulAction Γ X] [MulAction Γ' X']
    [Group G] [TopologicalSpace G] [Field k] {τ : Γ →* G} {τ' : Γ' →* G}

structure Equivalence (τ : Γ →* G) (X : Type) [MulAction Γ X]
    (τ' : Γ' →* G) (X' : Type) [MulAction Γ' X'] where
  e : Γ ≃* Γ'
  f : X ≃ X'
  a : G
  away : ∀ γ x, f (γ • x) = e γ • f x
  atPrime : ∀ γ, τ' (e γ) * a = a * τ γ

namespace Equivalence
variable (u : Equivalence τ X τ' X')

def symm : Equivalence τ' X' τ X where
  e := u.e.symm
  f := u.f.symm
  a := u.a⁻¹
  away γ x := by
    apply u.f.injective
    rw [u.away,Equiv.apply_symm_apply,Equiv.apply_symm_apply,MulEquiv.apply_symm_apply]
  atPrime γ := by
    rw [eq_inv_mul_iff_mul_eq,← mul_assoc,← u.atPrime,MulEquiv.apply_symm_apply,mul_inv_cancel_right]

def reindex {A B : Type} (f : A → B) (a : G) (v : functions B G k) : functions A G k := by
  let j (w : B → G → k) (x : A) (g : G) := w (f x) (a*g)
  refine ⟨j v.val,?_⟩
  have eq : (fun h => translate A G k h (j v.val)) =
      j ∘ (fun h => translate B G k h v.val) := by
    funext h x g
    change v.val (f x) (a*(g*h)) = v.val (f x) (a*g*h)
    rw [mul_assoc]
  change IsLocallyConstant _
  rw [eq]
  exact IsLocallyConstant.comp v.property _

def onCocycles : cycles τ' X' k →ₗ[k] cycles τ X k where
  toFun c := ⟨reindex (Prod.map u.e u.f) u.a c.val,by
    intro γ δ x g
    change c.val.val (u.e (γ*δ),u.f x) (u.a*g) =
      c.val.val (u.e γ,u.f (δ • x)) (u.a * (τ δ * g)) + c.val.val (u.e δ,u.f x) (u.a*g)
    rw [map_mul,c.property,u.away,← mul_assoc (τ' (u.e δ)),u.atPrime,mul_assoc]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coboundary (v : functions X' G k) :
    u.onCocycles (boundary τ' X' k v) = boundary τ X k (reindex u.f u.a v) := by
  apply Subtype.ext
  apply Subtype.ext
  funext p g
  change v.val (u.e p.1 • u.f p.2) (τ' (u.e p.1) * (u.a*g)) - v.val (u.f p.2) (u.a*g) =
    v.val (u.f (p.1 • p.2)) (u.a * (τ p.1 * g)) - v.val (u.f p.2) (u.a*g)
  rw [u.away,← mul_assoc (τ' _),u.atPrime,mul_assoc]

theorem back (c : cycles τ' X' k) : u.symm.onCocycles (u.onCocycles c) = c := by
  apply Subtype.ext
  apply Subtype.ext
  funext p g
  change c.val.val (u.e (u.e.symm p.1),u.f (u.f.symm p.2)) (u.a * (u.a⁻¹ * g)) = c.val.val p g
  rw [MulEquiv.apply_symm_apply,Equiv.apply_symm_apply,mul_inv_cancel_left]

variable [IsTopologicalGroup G]
include u in
theorem pullback (M : Model τ X k) (M' : Model τ' X' k) :
    ∃ j : M'.V →ₗ[k] M.V, Function.Injective j ∧ ∀ g v, j (M'.ρ g v) = M.ρ g (j v) := by
  have kill (c : cycles τ' X' k) (hc : M'.p c = 0) : M.p (u.onCocycles c) = 0 := by
    obtain ⟨v,rfl⟩ := (M'.zero _).mp hc
    exact (M.zero _).mpr ⟨_,(u.coboundary v).symm⟩
  obtain ⟨j,hj⟩ := descend (C := ↥(cycles τ' X' k)) (k := k) (V := M'.V) (Z := M.V)
    M'.p (M.p.comp u.onCocycles) M'.onto kill
  have value (c : cycles τ' X' k) : j (M'.p c) = M.p (u.onCocycles c) := hj c
  refine ⟨j,(injective_iff_map_eq_zero j).mpr ?_,?_⟩
  · intro v hv
    obtain ⟨c,rfl⟩ := M'.onto v
    rw [value] at hv
    obtain ⟨f,hf⟩ := (M.zero _).mp hv
    exact (M'.zero _).mpr ⟨reindex u.f.symm u.a⁻¹ f,
      (u.symm.coboundary f).symm.trans ((congrArg u.symm.onCocycles hf).trans (u.back c))⟩
  intro g v
  obtain ⟨c,rfl⟩ := M'.onto v
  rw [M'.equiv,value,value,M.equiv]
  apply congrArg M.p
  apply Subtype.ext
  apply Subtype.ext
  funext p h
  change c.val.val (u.e p.1,u.f p.2) (u.a*h*g) = c.val.val (u.e p.1,u.f p.2) (u.a*(h*g))
  rw [mul_assoc]

end Equivalence
end
end ACSP.Picard.Sim.Ball
