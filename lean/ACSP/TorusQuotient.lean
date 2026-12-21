import ACSP.Jacquet
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# A character quotient of a finitely generated torus module

First take a simple quotient over the commutative algebra generated
by the operators. Zariski's lemma and algebraic closedness put its
residue character in the original field of coefficients.
-/
namespace ACSP.Picard
open Module

variable {k V : Type*} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]

theorem residue_character (A : Type*) [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [Module A V] [IsScalarTower k A V]
    [Module.Finite A V] [Nontrivial V] :
    ∃ (φ : A →ₐ[k] k) (l : V →ₗ[k] k), (∃ v, l v ≠ 0) ∧
      ∀ a v, l (a • v) = φ a * l v := by
  obtain ⟨N,hn⟩ := IsCoatomic.exists_coatom (Submodule A V)
  have simple : IsSimpleModule A (V ⧸ N) := isSimpleModule_iff_isCoatom.mpr hn
  obtain ⟨I,max,⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp simple
  let _ := Ideal.Quotient.field I
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ I)
  let f : (A ⧸ I) →ₐ[k] k := IsAlgClosed.lift
  let p := e.toLinearMap.comp N.mkQ
  let l := f.toLinearMap.comp (p.restrictScalars k)
  refine ⟨f.comp (Ideal.Quotient.mkₐ k I),l,?_,?_⟩
  · obtain ⟨v,hv⟩ := (e.surjective.comp N.mkQ_surjective) 1
    change p v = 1 at hv
    exact ⟨v,show f (p v) ≠ 0 by rw [hv,map_one]; exact one_ne_zero⟩
  · intro a v
    change f (p (a • v)) = f (Ideal.Quotient.mk I a) * f (p v)
    rw [map_smul,← map_mul]
    rfl

variable {T : Type*} [CommGroup T] (ρ : T →* V ≃ₗ[k] V)

def operatorHom : T →* End k V where
  toFun t := (ρ t).toLinearMap
  map_one' := by rw [map_one]; rfl
  map_mul' := by intro a b; rw [map_mul]; rfl

omit [IsAlgClosed k] in
theorem finite_module (A : Subalgebra k (End k V)) (inside : ∀ t, operatorHom ρ t ∈ A)
    (s : Set V) (fin : s.Finite)
    (spans : Submodule.span k {v | ∃ t y, y ∈ s ∧ ρ t y = v} = ⊤) :
    Module.Finite A V := by
  constructor
  refine ⟨fin.toFinset,?_⟩
  rw [fin.coe_toFinset]
  let M := Submodule.span A s
  have le : Submodule.span k {v | ∃ t y, y ∈ s ∧ ρ t y = v} ≤ M.restrictScalars k := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,y,hy,rfl⟩
    exact M.smul_mem (⟨operatorHom ρ t,inside t⟩ : A) (Submodule.subset_span hy)
  exact top_unique (show ⊤ ≤ M.restrictScalars k from spans ▸ le)

open scoped IsMulCommutative in
theorem torus_quotient [Nontrivial V]
    (S : Set T) (fs : (operatorHom ρ '' S).Finite)
    (generated : ∀ t, operatorHom ρ t ∈ Submonoid.closure (operatorHom ρ '' S))
    (s : Set V) (fin : s.Finite)
    (spans : Submodule.span k {v | ∃ t y, y ∈ s ∧ ρ t y = v} = ⊤) :
    ∃ (χ : T →* kˣ) (l : V →ₗ[k] k), (∃ v, l v ≠ 0) ∧
      ∀ t v, l (ρ t v) = (χ t : k) * l v := by
  let A := Algebra.adjoin k (operatorHom ρ '' S)
  have pair : (operatorHom ρ '' S).Pairwise Commute := by
    rintro _ ⟨u,_,rfl⟩ _ ⟨v,_,rfl⟩ _
    exact (Commute.all u v).map (operatorHom ρ)
  let _ : IsMulCommutative A := Algebra.isMulCommutative_adjoin k pair
  have fg : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).mp
    ⟨fs.toFinset,by simp [A]⟩
  have inside (t) : operatorHom ρ t ∈ A :=
    (Submonoid.closure_le (S := A.toSubmonoid)).mpr Algebra.subset_adjoin (generated t)
  have := finite_module ρ A inside s fin spans
  obtain ⟨φ,l,nz,eq⟩ := residue_character (k := k) (V := V) A
  let χ := φ.toMonoidHom.comp ((operatorHom ρ).codRestrict A inside)
  exact ⟨χ.toHomUnits,l,nz,fun t v => eq ⟨_,inside t⟩ v⟩

open Topology Filter

theorem compact_generators [Nontrivial V] [TopologicalSpace T]
    (sm : ∀ v, IsLocallyConstant (fun t => ρ t v))
    (S : Set T) (cp : IsCompact S) (gen : Submonoid.closure S = ⊤)
    (s : Set V) (fin : s.Finite)
    (spans : Submodule.span k {v | ∃ t y, y ∈ s ∧ ρ t y = v} = ⊤) :
    ∃ (χ : T →* kˣ) (l : V →ₗ[k] k), (∃ v, l v ≠ 0) ∧
      ∀ t v, l (ρ t v) = (χ t : k) * l v := by
  have lc : IsLocallyConstant (operatorHom ρ) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    have localEq : ∀ᶠ u in 𝓝 t, ∀ y ∈ s, ρ u y = ρ t y :=
      (eventually_all_finite fin).mpr (fun y _ => (IsLocallyConstant.iff_eventually_eq _).mp (sm y) t)
    filter_upwards [localEq] with u hu
    apply LinearMap.ext_on spans
    rintro _ ⟨r,y,hy,rfl⟩
    change ρ u (ρ r y) = ρ t (ρ r y)
    rw [← LinearEquiv.mul_apply,← map_mul,mul_comm,map_mul,LinearEquiv.mul_apply,hu y hy,
      ← LinearEquiv.mul_apply,← map_mul,mul_comm,map_mul,LinearEquiv.mul_apply]
  let _ := isCompact_iff_compactSpace.mp cp
  have fs : (operatorHom ρ '' S).Finite :=
    (lc.comp_continuous (continuous_subtype_val (p := fun x => x ∈ S))).range_finite.subset
      (by rintro _ ⟨u,hu,rfl⟩; exact ⟨⟨u,hu⟩,rfl⟩)
  apply torus_quotient ρ S fs _ s fin spans
  intro t
  rw [← MonoidHom.map_mclosure,gen]
  exact ⟨t,trivial,rfl⟩

end ACSP.Picard
