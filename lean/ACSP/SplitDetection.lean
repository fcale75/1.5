import ACSP.SplitUnary
import ACSP.LineEigen

/-!
# The unary comparison bounds rank at a second split place

Restrict the eigenspace at the second place to the perpendicular.
The detecting translate can be chosen to commute with both local
actions. Contract by an arbitrary linear functional. Then every
resulting scalar function vanishes at the identity by the unary test.
-/
namespace ACSP
open OddDivision Sp Sp.Line Matrix Filter Topology Shear
noncomputable section
variable {G T S R N I X Y H k : Type} [Group G] [Group T] [Group S] [Group R]
    [TopologicalSpace T] [Field k] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup H] [Module k H]

def DetectTwo (τ : T →* X ≃ₗ[k] X) (i : S →* T) (σ : R →* X ≃ₗ[k] X)
    (res : X →ₗ[k] H) : Prop :=
  ∀ x : X, x ≠ 0 → ∃ B : X →ₗ[k] X,
    (∀ a x, B (τ (i a) x) = τ (i a) (B x)) ∧
    (∀ g x, B (σ g x) = σ g (B x)) ∧ res (B x) ≠ 0

variable {ρ : G →* X ≃ₗ[k] X} {τ : T →* X ≃ₗ[k] X} {σ : R →* X ≃ₗ[k] X}
    {res : X →ₗ[k] H} {Δ : Subgroup T} {i : S →* T} {Ω : I → S →* Y ≃ₗ[k] Y}
    {u : T} {j : N → T} {a : k}

theorem exclude_joint (models : ContainsUnary ρ τ i Ω) (detect : DetectTwo τ i σ res)
    (smooth : ∀ x, IsLocallyConstant (fun t => τ t x))
    (rational : ∀ δ ∈ Δ, ∀ x, res (τ δ x) = res x)
    (unary : ∀ c, UnaryExclusion Δ i j u a (Ω c))
    (W : Submodule k X) (stable : ∀ g x, x ∈ W → ρ g x ∈ W)
    (fixed : ∀ x ∈ W, ∀ B : X →ₗ[k] X, (∀ g x, B (σ g x) = σ g (B x)) →
      ∀ z, τ (j z) (B x) = B x)
    (eigen : ∀ x ∈ W, ∀ B : X →ₗ[k] X, (∀ g x, B (σ g x) = σ g (B x)) →
      τ u (B x) = a • B x) : W = ⊥ := by
  by_contra ne
  obtain ⟨c,l,eqv,mem,y,ny⟩ := models W ne stable
  obtain ⟨B,hB,hσ,hit⟩ := detect _ ny
  apply hit
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro f
  let b := coefficient τ res f (B.comp l)
  have result : b y 1 = 0 := by
    apply unary c
    · intro v
      exact (smooth (B (l v))).comp (fun x => f (res x))
    · intro v δ hd t
      change f (res (τ (δ*t) (B (l v)))) = _
      rw [map_mul,LinearEquiv.mul_apply,rational _ hd]
      rfl
    · intro g v t
      change f (res (τ t (B (l (Ω c g v))))) = f (res (τ (t*i g) (B (l v))))
      rw [eqv,hB,map_mul,LinearEquiv.mul_apply]
    · intro v t z
      change f (res (τ (t*j z) (B (l v)))) = _
      rw [map_mul,LinearEquiv.mul_apply,fixed _ (mem v) B hσ]
      rfl
    · intro v t
      change f (res (τ (t*u) (B (l v)))) = _
      rw [map_mul,LinearEquiv.mul_apply,eigen _ (mem v) B hσ,map_smul,map_smul,map_smul,smul_eq_mul]
      rfl
  change f (res (τ 1 (B (l y)))) = 0 at result
  rw [map_one] at result
  exact result

end
end ACSP
