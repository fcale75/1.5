import ACSP.FiniteKernelLaw
import ACSP.OneResidualModel

/-! # A finite model of the residual representation at a single place -/
namespace ACSP.TwoLines
open AlgebraicGeometry CategoryTheory MonObj Matrix FiniteKernel
open scoped Matrix
noncomputable section
variable {R Ω k W G : Type} [CommRing R] [Field Ω] [Algebra R Ω] [Field k] [Group W] [Group G]
    {τ : W →* (Ω ≃ₐ[R] Ω)} {j : W →* G} {ρ : G →* GL (Fin 2) k}

/-- A finite group scheme whose geometric points form a spanning additive
subgroup of the residual representation at the chosen place. No action
of the coefficient ring on the group scheme is needed. -/
structure ResidualScheme (τ : W →* (Ω ≃ₐ[R] Ω)) (j : W →* G) (ρ : G →* GL (Fin 2) k) where
  H : Over (Spec (CommRingCat.of R))
  [grp : GrpObj H]
  [finite : IsFinite H.hom]
  label : (base R Ω ⟶ H) → Fin 2 → k
  inj : Function.Injective label
  mul : ∀ x y, label (x*y) = label x + label y
  span : Submodule.span k (Set.range label) = ⊤
  action : ∀ g x, label (change (τ g).toAlgHom ≫ x) = (ρ (j g)).val *ᵥ label x

attribute [local instance] ResidualScheme.grp ResidualScheme.finite
namespace ResidualScheme
variable (D : ResidualScheme τ j ρ)

def image : AddSubgroup (Fin 2 → k) where
  carrier := Set.range D.label
  zero_mem' := ⟨1,by
    have z := D.mul 1 1
    rw [_root_.one_mul] at z
    exact add_left_cancel ((add_zero _).trans z).symm⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x*y,D.mul _ _⟩
  neg_mem' := by
    rintro _ ⟨x,rfl⟩
    refine ⟨x⁻¹,eq_neg_of_add_eq_zero_right ?_⟩
    rw [← D.mul,mul_inv_cancel]
    have z := D.mul 1 1
    rw [_root_.one_mul] at z
    exact add_left_cancel ((add_zero _).trans z).symm

include D in
theorem model : HasModel τ j ρ := by
  obtain ⟨A,ring,alg,fin,⟨i⟩⟩ := coordinates (H := D.H)
  choose p hp using fun z : D.image => (show ∃ x, D.label x = z.val from z.property)
  have prod (x y : D.image) : p x * p y = p (x+y) := by
    apply D.inj
    rw [D.mul,hp,hp,hp]
    rfl
  refine ⟨⟨A,⟨D.image,D.span,?_,comult i,(FiniteKernel.points i Ω).symm ∘ p,
    (FiniteKernel.points i Ω).symm.injective.comp ?_,?_,?_⟩⟩⟩
  · rintro g _ ⟨x,rfl⟩
    exact ⟨_,D.action g x⟩
  · intro x y h
    exact Subtype.ext ((hp x).symm.trans ((congrArg D.label h).trans (hp y)))
  · intro x y a
    have h := comult_law i (p x) (p y)
    rw [prod] at h
    exact DFunLike.congr_fun h a
  intro g x y h a
  have eq : change (τ g).toAlgHom ≫ p x = p y := by
    apply D.inj
    rw [D.action,hp,hp,h]
  have f := points_change i (p x) (τ g)
  rw [eq] at f
  exact DFunLike.congr_fun f a

end ResidualScheme
end
end ACSP.TwoLines
