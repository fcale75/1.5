import ACSP.IsometryPolynomials
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # The diagonal quaternionic group is affine of finite presentation

The universal point is an isometry over the quotient of the polynomial ring.
Every isometry over every commutative algebra is its image by a unique algebra map.
-/
namespace ACSP.Hermitian.ScalarPoints
open MvPolynomial
noncomputable section
variable {F I R : Type} [Field F] [Fintype I] [DecidableEq I] (a b : F) (d : I → Fˣ)

def AffineForm : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra F A), Algebra.FinitePresentation F A ∧
    ∃ u : (diagonal a b (algebraMap F A) d).group,
      ∀ (S : Type) [CommRing S] [Algebra F S], Function.Bijective
        (fun f : A →ₐ[F] S => push a b d _ _ f.toRingHom f.comp_algebraMap u)

namespace Equations
def relations : Ideal (Poly F I) := Ideal.span (Set.range (equations a b d))

abbrev AlgebraOf := (Poly F I) ⧸ (relations a b d)

abbrev project : Poly F I →ₐ[F] AlgebraOf a b d := Ideal.Quotient.mkₐ F (relations a b d)

omit [DecidableEq I] in
theorem finite : Algebra.FinitePresentation F (AlgebraOf a b d) := by
  apply Algebra.FinitePresentation.of_surjective (Ideal.Quotient.mkₐ_surjective F (relations a b d))
  exact (Ideal.Quotient.mkₐ_ker F (relations a b d)).symm ▸
    (show (relations a b d).FG from Submodule.fg_span (Set.finite_range (equations a b d)))

theorem generic_point :
    ∃ u : (herm a b d (AlgebraOf a b d)).group, ∀ l,
      project a b d (X l) = entries a b d u l := by
  apply (solutions a b d (project a b d)).mp
  intro l
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span (Set.mem_range_self l)

variable [CommRing R] [Algebra F R]
theorem specialize (g : (herm a b d R).group) :
    ∃ f : AlgebraOf a b d →ₐ[F] R, ∀ l, f (project a b d (X l)) = entries a b d g l := by
  let φ : Poly F I →ₐ[F] R := aeval (entries a b d g)
  have e : ∀ l, φ (equations a b d l) = 0 :=
    (solutions a b d φ).mpr ⟨g,fun l => aeval_X _ l⟩
  have h : relations a b d ≤ RingHom.ker φ.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨l,rfl⟩
    exact e l
  let f := Ideal.Quotient.liftₐ (relations a b d) φ (fun p hp => h hp)
  refine ⟨f,fun l => ?_⟩
  change (f.comp (project a b d)) (X l) = _
  rw [show f.comp (project a b d) = φ from Ideal.Quotient.liftₐ_comp _ _ _]
  exact aeval_X _ l

theorem universal (u : (herm a b d (AlgebraOf a b d)).group)
    (hu : ∀ l, project a b d (X l) = entries a b d u l) :
    Function.Bijective (fun f : AlgebraOf a b d →ₐ[F] R =>
      push a b d _ _ f.toRingHom f.comp_algebraMap u) := by
  have eq (f : AlgebraOf a b d →ₐ[F] R) (l : Vars I) :
      entries a b d (R := R) (push a b d _ _ f.toRingHom f.comp_algebraMap u) l =
        f (project a b d (X l)) := by rw [entries_push,hu]
  constructor
  · intro f g e
    apply Ideal.Quotient.algHom_ext F
    apply MvPolynomial.algHom_ext
    intro l
    change f (project a b d (X l)) = g (project a b d (X l))
    exact (eq f l).symm.trans ((congrArg (fun z => entries a b d (R := R) z l) e).trans (eq g l))
  intro g
  obtain ⟨f,hf⟩ := specialize a b d g
  exact ⟨f,entries_injective a b d (funext fun l => (eq f l).trans (hf l))⟩

end Equations
open Equations

theorem affine_form : AffineForm a b d := by
  obtain ⟨u,hu⟩ := generic_point a b d
  exact ⟨AlgebraOf a b d,inferInstance,inferInstance,finite a b d,u,
    fun _ _ _ => universal a b d u hu⟩

end
end ACSP.Hermitian.ScalarPoints
