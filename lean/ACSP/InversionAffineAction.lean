import ACSP.AffineTrace
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Inversion on an affine open away from the origin

An invariant maximal ideal alone does not give a fixed field-valued
point. If all the differences vanish in the residue field, the quotient
map itself is fixed. This is exactly what the trace argument needs.
-/
namespace ACSP.Inversion.ProjectivePair
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}

variable {k : Type} [Field k] [IsAlgClosed k] {p : X ⟶ Spec (CommRingCat.of k)}

/-- A field of finite type over an algebraically closed field has
a rational point over the base. -/
theorem field_section {K : Type} [Field K]
    (f : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] :
    ∃ g : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of K), g ≫ f = 𝟙 _ := by
  let b := Spec.preimage f
  have h : LocallyOfFiniteType (Spec.map b) := by rw [Spec.map_preimage]; infer_instance
  have ft : b.hom.FiniteType := HasRingHomProperty.Spec_iff.mp h
  let _ : Algebra k K := b.hom.toAlgebra
  have : Algebra.FiniteType k K := ft
  have := finite_of_finite_type_of_isJacobsonRing k K
  let r : K →ₐ[k] k := IsAlgClosed.lift
  let a := CommRingCat.ofHom r.toRingHom
  have left : b ≫ a = 𝟙 _ := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact fun x => r.commutes x
  refine ⟨Spec.map a,?_⟩
  have e : Spec.map b = f := Spec.map_preimage f
  rw [← e,← Spec.map_comp,left,Spec.map_id]

def OnlyOrigin (p : X ⟶ Spec (CommRingCat.of k)) (s : X ⟶ X) (o : X) : Prop :=
  ∀ x : Spec (CommRingCat.of k) ⟶ X, x ≫ p = 𝟙 _ → x ≫ s = x → o ∈ Set.range x

variable [LocallyOfFiniteType p]

theorem free_on_affine (only : OnlyOrigin p s o) {R : CommRingCat.{0}}
    (i : Spec R ⟶ X) [IsOpenImmersion i] (away : o ∉ Set.range i)
    (σ : R ⟶ R) (comm : Spec.map σ ≫ i = i ≫ s) :
    Free σ.hom := by
  intro m hm
  by_contra! h
  let _ := Ideal.Quotient.field m
  let q : R ⟶ CommRingCat.of (R ⧸ m) := CommRingCat.ofHom (Ideal.Quotient.mk m)
  have e : σ ≫ q = q := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact Ideal.Quotient.eq.mpr (h a)
  have fix : (Spec.map q ≫ i) ≫ s = Spec.map q ≫ i := by
    rw [Category.assoc,← comm,← Category.assoc,← Spec.map_comp,e]
  have : IsClosedImmersion (Spec.map q) :=
    IsClosedImmersion.spec_of_surjective q Ideal.Quotient.mk_surjective
  obtain ⟨g,hg⟩ := field_section ((Spec.map q ≫ i) ≫ p)
  obtain ⟨z,hz⟩ := only (g ≫ Spec.map q ≫ i) (by rw [Category.assoc]; exact hg)
    (by rw [Category.assoc,fix])
  exact away ⟨Spec.map q (g z),hz⟩

theorem affine_action (inv : s ≫ s = 𝟙 X) {U : X.Opens} (aff : IsAffineOpen U)
    (stable : ∀ z, s z ∈ U ↔ z ∈ U) :
    ∃ σ : Γ(X,U) ⟶ Γ(X,U), Spec.map σ ≫ aff.fromSpec = aff.fromSpec ≫ s ∧
      Function.Involutive σ.hom := by
  let i := aff.fromSpec
  have sub : Set.range (i ≫ s) ⊆ Set.range i := by
    rintro _ ⟨z,rfl⟩
    rw [show Set.range i = (U : Set X) from aff.range_fromSpec]
    apply (stable (i z)).mpr
    change i z ∈ (U : Set X)
    rw [← aff.range_fromSpec]
    exact Set.mem_range_self z
  let a := IsOpenImmersion.lift i (i ≫ s) sub
  have eq : a ≫ i = i ≫ s := IsOpenImmersion.lift_fac _ _ _
  have sq : a ≫ a = 𝟙 _ := by
    apply (cancel_mono i).mp
    rw [Category.assoc,eq,← Category.assoc,eq,Category.assoc,inv,
      Category.comp_id,Category.id_comp]
  let σ := Spec.preimage a
  have spec : Spec.map σ = a := Spec.map_preimage a
  refine ⟨σ,by rw [spec]; exact eq,?_⟩
  have e : σ ≫ σ = 𝟙 _ := Spec.map_injective (by rw [Spec.map_comp,spec,sq,Spec.map_id])
  intro x
  exact congrArg (fun f : Γ(X,U) ⟶ Γ(X,U) => f.hom x) e

theorem trace (inv : s ≫ s = 𝟙 X) (only : OnlyOrigin p s o) {U : X.Opens}
    (aff : IsAffineOpen U) (stable : ∀ z, s z ∈ U ↔ z ∈ U) (away : o ∉ U) :
    ∃ σ : Γ(X,U) ⟶ Γ(X,U), Spec.map σ ≫ aff.fromSpec = aff.fromSpec ≫ s ∧
      Function.Involutive σ.hom ∧ Free σ.hom ∧ ∃ t, t + σ.hom t = 1 := by
  obtain ⟨σ,hσ,sq⟩ := affine_action inv aff stable
  have free := free_on_affine only aff.fromSpec (by rwa [aff.range_fromSpec]) σ hσ
  exact ⟨σ,hσ,sq,free,trace_one sq free⟩

end
end ACSP.Inversion.ProjectivePair
