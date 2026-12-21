import ACSP.BallTranslation

/-!
# A change of basis in the local group of the surface

If τ' is conjugate to τ by a, the map (x,g) ↦ (x,ag)
commutes with the rational action and with all right translations.
Pullback gives the same representation of the local group on
cohomology, even before taking any isotypic component.
-/
namespace ACSP.Picard.Sim.Ball
open Frequency
noncomputable section
variable {Γ X G k : Type} [Group Γ] [MulAction Γ X] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [Field k]

def pull {A : Type} (a : G) (f : functions A G k) : functions A G k := by
  let t (v : A → G → k) (x : A) (g : G) := v x (a*g)
  refine ⟨t f.val,?_⟩
  have e : (fun h => translate A G k h (t f.val)) =
      t ∘ (fun h => translate A G k h f.val) := by
    funext h x g
    change f.val x (a * (g*h)) = f.val x (a*g*h)
    rw [mul_assoc]
  change IsLocallyConstant _
  rw [e]
  exact IsLocallyConstant.comp f.property _

variable {τ τ' : Γ →* G} {a : G} (eq : ∀ γ, τ' γ * a = a * τ γ)

def change (X k : Type) [MulAction Γ X] [Field k]
    (eq : ∀ γ, τ' γ * a = a * τ γ) : cycles τ' X k →ₗ[k] cycles τ X k where
  toFun c := ⟨pull a c.val,by
    intro γ δ x g
    change c.val.val (γ*δ,x) (a*g) =
      c.val.val (γ,δ • x) (a * (τ δ * g)) + c.val.val (δ,x) (a*g)
    rw [c.property,← mul_assoc (τ' δ),eq,mul_assoc]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsTopologicalGroup G] in
theorem change_boundary (f : functions X G k) :
    change X k eq (boundary τ' X k f) = boundary τ X k (pull a f) := by
  apply Subtype.ext
  apply Subtype.ext
  funext p g
  change f.val (p.1 • p.2) (τ' p.1 * (a*g)) - f.val p.2 (a*g) =
    f.val (p.1 • p.2) (a * (τ p.1 * g)) - f.val p.2 (a*g)
  rw [← mul_assoc (τ' p.1),eq,mul_assoc]

theorem change_translate (c : cycles τ' X k) (g : G) :
    change X k eq (onCycles τ' X k g c) = onCycles τ X k g (change X k eq c) := by
  apply Subtype.ext
  apply Subtype.ext
  funext p h
  change c.val.val p (a*h*g) = c.val.val p (a * (h*g))
  rw [mul_assoc]

include eq in
theorem conjugate (M : Model τ X k) (M' : Model τ' X k) :
    ∃ F : M'.V →ₗ[k] M.V, Function.Bijective F ∧ ∀ g v, F (M'.ρ g v) = M.ρ g (F v) := by
  let e := change X k eq
  have kill (c : cycles τ' X k) (hc : M'.p c = 0) : M.p (e c) = 0 := by
    obtain ⟨f,rfl⟩ := (M'.zero _).mp hc
    exact (M.zero _).mpr ⟨_,(change_boundary eq f).symm⟩
  obtain ⟨F,hF⟩ := descend (C := ↥(cycles τ' X k)) (k := k) (V := M'.V) (Z := M.V)
    M'.p (M.p.comp e) M'.onto kill
  have applyF (c : cycles τ' X k) : F (M'.p c) = M.p (e c) := hF c
  have inv (γ : Γ) : τ γ * a⁻¹ = a⁻¹ * τ' γ := by
    rw [eq_inv_mul_iff_mul_eq,← mul_assoc,← eq,mul_inv_cancel_right]
  let j := change X k inv
  have left (c : cycles τ' X k) : j (e c) = c := by
    apply Subtype.ext
    apply Subtype.ext
    funext p g
    change c.val.val p (a * (a⁻¹ * g)) = _
    rw [mul_inv_cancel_left]
  refine ⟨F,⟨(injective_iff_map_eq_zero F).mpr ?_,?_⟩,?_⟩
  · intro v hv
    obtain ⟨c,rfl⟩ := M'.onto v
    rw [applyF] at hv
    obtain ⟨f,hf⟩ := (M.zero _).mp hv
    exact (M'.zero _).mpr ⟨pull a⁻¹ f,
      (change_boundary inv f).symm.trans ((congrArg j hf).trans (left c))⟩
  · intro v
    obtain ⟨c,rfl⟩ := M.onto v
    refine ⟨M'.p (j c),?_⟩
    rw [applyF]
    apply congrArg M.p
    apply Subtype.ext
    apply Subtype.ext
    funext p g
    change c.val.val p (a⁻¹ * (a * g)) = _
    rw [inv_mul_cancel_left]
  intro g v
  obtain ⟨c,rfl⟩ := M'.onto v
  rw [M'.equiv,applyF,applyF,M.equiv]
  exact congrArg M.p (change_translate eq c g)

end
end ACSP.Picard.Sim.Ball

