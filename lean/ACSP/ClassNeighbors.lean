import ACSP.Unary
import Mathlib.GroupTheory.DoubleCoset

/-!
# Neighbor operators on the actual double quotient

Use a set of representatives for the cosets dU in a double coset UaU.
Left multiplication by U permutes them. The sum can thus be evaluated
at any representative of a class in Γ ∖ A / U.
-/
namespace ACSP.ClassSet
open DoubleCoset
noncomputable section
variable {A R : Type*} [Group A] [CommRing R] {Γ U : Subgroup A} {S : Finset A}

abbrev Classes (Γ U : Subgroup A) := DoubleCoset.Quotient (Γ : Set A) U

structure Representatives (U : Subgroup A) (S : Finset A) : Prop where
  distinct : ∀ x ∈ S, ∀ y ∈ S, x⁻¹*y ∈ U → x = y
  cover : ∀ w ∈ U, ∀ x ∈ S, ∃ y ∈ S, y⁻¹*(w*x) ∈ U

theorem Representatives.of_double_coset (a : A)
    (rep : ∀ x ∈ S, x ∈ doubleCoset a U U)
    (one : ∀ x ∈ doubleCoset a U U, ∃! y, y ∈ S ∧ y⁻¹*x ∈ U) : Representatives U S where
  distinct x hx y hy e := (one y (rep y hy)).unique ⟨hx,e⟩ ⟨hy,by simp⟩
  cover w hw x hx := by
    obtain ⟨b,hb,c,hc,rfl⟩ := mem_doubleCoset.mp (rep x hx)
    exact (one _ (mem_doubleCoset.mpr
      ⟨w*b,U.mul_mem hw hb,c,hc,by simp only [mul_assoc]⟩)).exists

theorem Representatives.permute (h : Representatives U S) (w : A) (hw : w ∈ U) :
    ∃ p : Equiv.Perm S, ∀ x : S, (p x).val⁻¹*(w*x.val) ∈ U := by
  have find (x : S) : ∃ y : S, y.val⁻¹*(w*x.val) ∈ U := by
    obtain ⟨y,hy,e⟩ := h.cover w hw x.val x.property
    exact ⟨⟨y,hy⟩,e⟩
  choose f hf using find
  have inj : Function.Injective f := by
    intro x y eq
    have e := U.mul_mem (U.inv_mem (hf x)) (hf y)
    rw [eq] at e
    apply Subtype.ext
    apply h.distinct _ x.property _ y.property
    simpa [mul_assoc] using e
  exact ⟨Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩,hf⟩

def hecke (R : Type*) [CommRing R] (Γ U : Subgroup A) (S : Finset A) :
    (Classes Γ U → R) →ₗ[R] Classes Γ U → R where
  toFun f c := ∑ d ∈ S, f (mk Γ U (c.out*d))
  map_add' := by intro f g; ext c; simp [Finset.sum_add_distrib]
  map_smul' := by intro r f; ext c; simp [Finset.mul_sum]

theorem hecke_apply (h : Representatives U S) (f : Classes Γ U → R) (x : A) :
    hecke R Γ U S f (mk Γ U x) = ∑ d ∈ S, f (mk Γ U (x*d)) := by
  change ∑ d ∈ S, f (mk Γ U ((mk Γ U x).out*d)) = _
  obtain ⟨γ,hγ,w,hw,e⟩ := mk_out_eq_mul Γ U x
  obtain ⟨p,hp⟩ := h.permute w hw
  rw [← Finset.sum_coe_sort S,← Finset.sum_coe_sort S]
  apply Fintype.sum_equiv p
  intro d
  apply congrArg f
  symm
  apply DoubleCoset.eq.mpr
  refine ⟨γ,hγ,_,hp d,?_⟩
  rw [e]
  simp [mul_assoc]

def translate (R : Type*) [CommRing R] (Γ U : Subgroup A) (a : A) :
    (Classes Γ U → R) →ₗ[R] Classes Γ U → R where
  toFun f c := f (mk Γ U (c.out*a))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem translate_apply {a : A} (ha : a ∈ Subgroup.normalizer (U : Set A))
    (f : Classes Γ U → R) (x : A) :
    translate R Γ U a f (mk Γ U x) = f (mk Γ U (x*a)) := by
  change f (mk Γ U ((mk Γ U x).out*a)) = _
  obtain ⟨γ,hγ,w,hw,e⟩ := mk_out_eq_mul Γ U x
  apply congrArg f
  symm
  apply DoubleCoset.eq.mpr
  exact ⟨γ,hγ,_,(Subgroup.mem_normalizer_iff''.mp ha w).mp hw,by rw [e]; simp [mul_assoc]⟩

end
end ACSP.ClassSet
