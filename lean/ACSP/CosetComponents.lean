import ACSP.SingularPullback
import ACSP.BallTranslation

/-!
# The set of components before taking the rational quotient

The labels are a coset away from t and a coset at t. A cocycle fixed
by the principal subgroup defines a cocycle on these labels.
-/
namespace ACSP.Picard.Sim.Ball
open Singular
noncomputable section
variable {Γ I : Type} [Group Γ] {t : ℕ} [Fact t.Prime] {τ : Γ →* GroupAt ℚ_[t] I}
    {X k : Type} [MulAction Γ X] [Field k] {q : ℕ}
local notation "G" => GroupAt ℚ_[t] I

structure Labels (τ : Γ →* G) (X : Type) (q : ℕ) where
  away : X
  localCoset : G ⧸ fullLevel t I q

namespace Labels

instance : MulAction Γ (Labels τ X q) where
  smul γ b := ⟨γ • b.away,τ γ • b.localCoset⟩
  one_smul b := by
    change (⟨(1:Γ) • b.away,τ 1 • b.localCoset⟩ : Labels τ X q) = b
    rw [map_one,one_smul,one_smul]
  mul_smul γ δ b := by
    change (⟨(γ*δ) • b.away,τ (γ*δ) • b.localCoset⟩ : Labels τ X q) =
      ⟨γ • δ • b.away,τ γ • τ δ • b.localCoset⟩
    rw [map_mul,mul_smul,mul_smul]

def atPoint (τ : Γ →* G) (q : ℕ) (x : X) (g : G) : Labels τ X q :=
  ⟨x,QuotientGroup.mk g⟩

omit [MulAction Γ X] in
theorem every (b : Labels τ X q) : ∃ x g, b = atPoint τ q x g := by
  obtain ⟨x,z⟩ := b
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective z
  exact ⟨x,g,rfl⟩

theorem descend_function {A : Type} (f : G → A)
    (h : ∀ g u, u ∈ fullLevel t I q → f (g*u) = f g) :
    ∃ d : G ⧸ fullLevel t I q → A, ∀ g, d (QuotientGroup.mk g) = f g := by
  refine ⟨Quotient.lift f ?_,fun _ => rfl⟩
  intro g g' e
  have eq := h g (g⁻¹*g') (QuotientGroup.leftRel_apply.mp e)
  rwa [mul_inv_cancel_left,eq_comm] at eq

def fromLevel (c : atLevel τ X k q) : actionCycles Γ (Labels τ X q) k := by
  choose d hd using fun (γ : Γ) (x : X) =>
    descend_function (c.val.val.val (γ,x)) (right c γ x)
  refine ⟨fun γ b => d γ b.away b.localCoset,?_⟩
  intro γ δ b
  obtain ⟨x,g,rfl⟩ := every b
  change d (γ*δ) x (QuotientGroup.mk g) =
    d γ (δ • x) (QuotientGroup.mk (τ δ*g)) + d δ x (QuotientGroup.mk g)
  rw [hd,hd,hd]
  exact cocycle c _ _ _ _

theorem fromLevel_point (c : atLevel τ X k q) (γ : Γ) (x : X) (g : G) :
    (fromLevel c).val γ (atPoint τ q x g) = c.val.val.val (γ,x) g :=
  (descend_function (c.val.val.val (γ,x)) (right c γ x)).choose_spec g

def readLevel (τ : Γ →* G) (X k : Type) [MulAction Γ X] [Field k] (q : ℕ) :
    atLevel τ X k q →ₗ[k] actionCycles Γ (Labels τ X q) k where
  toFun := fromLevel
  map_add' c d := by
    apply Subtype.ext
    funext γ b
    obtain ⟨x,g,rfl⟩ := every b
    change _ = (fromLevel c).val γ (atPoint τ q x g) + (fromLevel d).val γ (atPoint τ q x g)
    rw [fromLevel_point,fromLevel_point,fromLevel_point]
    rfl
  map_smul' r c := by
    apply Subtype.ext
    funext γ b
    obtain ⟨x,g,rfl⟩ := every b
    change _ = r • (fromLevel c).val γ (atPoint τ q x g)
    rw [fromLevel_point,fromLevel_point]
    rfl

end Labels
end
end ACSP.Picard.Sim.Ball
