import ACSP.FirstSpaceOperators
import ACSP.FiniteKernelPoints

/-! # Commuting with translation on the product of a group and an affine scheme -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules TensorProduct
noncomputable section
variable {k : Type} [Field k] [CharP k 2]
set_option maxHeartbeats 1000000
namespace FirstSpace
variable {D : FirstSpace k} {A : Type} [CommRing A] [Algebra k A]

open MonObj ACSP.TwoLines.FiniteKernel

abbrev overSpace (D : FirstSpace k) := Over.mk D.p

def Map.underlying {C : FirstSpace k} (a : Map C D) : D.overSpace ⟶ C.overSpace :=
  Over.homMk a.f a.over

namespace BaseChange.Operator
variable {V : Type} [AddCommGroup V] [Module k V]
    {j : V ≃ₗ[k] D.H1} {U : BaseChange j A}

theorem over_affine (r : U.Operator) (surj : Function.Surjective U.P.sections)
    (ρ : U.space.overSpace ⟶ base k A) :
    r.m.underlying ≫ ρ = ρ := by
  ext1
  change r.m.f ≫ ρ.left = ρ.left
  have : IsAffine (base k A).left := by
    change IsAffine (Spec (CommRingCat.of A))
    infer_instance
  apply ext_of_isAffine
  have h : r.m.f.appTop = 𝟙 _ := by
    ext x
    obtain ⟨a,rfl⟩ := surj x
    exact r.over a
  rw [Scheme.Hom.comp_appTop,h,Category.comp_id]

variable {X : Over (Spec (CommRingCat.of k))} [GrpObj X]

theorem commute_translation (r s : U.Operator) (surj : Function.Surjective U.P.sections)
    (π : U.space.overSpace ⟶ X) (ρ : U.space.overSpace ⟶ base k A)
    (joint : ∀ f g : U.space.overSpace ⟶ U.space.overSpace,
      f ≫ π = g ≫ π → f ≫ ρ = g ≫ ρ → f = g)
    (x : base k A ⟶ X) (trans : s.m.underlying ≫ π = π * (ρ ≫ x))
    (g : X ⟶ X) [IsMonHom g] (act : r.m.underlying ≫ π = π ≫ g)
    (fix : x ≫ g = x) : r.m.f ≫ s.m.f = s.m.f ≫ r.m.f := by
  have hr := r.over_affine surj ρ
  have hs := s.over_affine surj ρ
  have eq : r.m.underlying ≫ s.m.underlying = s.m.underlying ≫ r.m.underlying := by
    apply joint
    · rw [Category.assoc,trans,comp_mul,act,← Category.assoc _ ρ,hr,
        Category.assoc,act,← Category.assoc _ π,trans,mul_comp,Category.assoc,fix]
    · rw [Category.assoc,hs,Category.assoc,hr,hs]
  exact congrArg (fun h : U.space.overSpace ⟶ U.space.overSpace => h.left) eq

end BaseChange.Operator
end FirstSpace
end
end ACSP.Inversion.ProjectivePair.Cech
