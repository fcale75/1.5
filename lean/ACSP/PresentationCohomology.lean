import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel

/-! # First group cohomology from a presentation

Assign a vector to each generator. The translation part of the
affine action on a word is linear in the assignment. The action
descends exactly when these translation parts vanish on the relators.
-/
namespace ACSP.Presentation
open groupCohomology Module
noncomputable section
variable {k G : Type} [Field k] [Group G] (V : Rep k G)

@[ext] structure Aff (V : Rep k G) where
  base : G
  vec : V

instance : Group (Aff V) where
  one := ⟨1,0⟩
  mul u v := ⟨u.base*v.base,V.ρ u.base v.vec + u.vec⟩
  inv u := ⟨u.base⁻¹,-(V.ρ u.base⁻¹ u.vec)⟩
  one_mul u := by
    apply Aff.ext
    · exact one_mul _
    change V.ρ 1 u.vec + 0 = _
    simp
  mul_one u := by
    apply Aff.ext
    · exact mul_one _
    change V.ρ u.base 0 + u.vec = _
    simp
  mul_assoc u v w := by
    apply Aff.ext
    · exact mul_assoc _ _ _
    change V.ρ (u.base*v.base) w.vec + (V.ρ u.base v.vec + u.vec) =
      V.ρ u.base (V.ρ v.base w.vec + v.vec) + u.vec
    rw [map_mul,Module.End.mul_apply,map_add,add_assoc]
  inv_mul_cancel u := by
    apply Aff.ext
    · exact inv_mul_cancel _
    exact add_neg_cancel _

def project : Aff V →* G where
  toFun := Aff.base
  map_mul' _ _ := rfl
  map_one' := rfl

def asPerm : Aff V →* Equiv.Perm V where
  toFun u :=
    { toFun := fun z => V.ρ u.base z + u.vec
      invFun := fun z => V.ρ u.base⁻¹ (z - u.vec)
      left_inv := fun z => by
        dsimp only
        rw [add_sub_cancel_right,← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one]
        rfl
      right_inv := fun z => by
        dsimp only
        rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one]
        exact sub_add_cancel _ _ }
  map_one' := by
    ext z
    change V.ρ 1 z + 0 = z
    simp
  map_mul' u v := by
    ext z
    change V.ρ (u.base*v.base) z + (V.ρ u.base v.vec + u.vec) =
      V.ρ u.base (V.ρ v.base z + v.vec) + u.vec
    rw [map_mul,Module.End.mul_apply,map_add,add_assoc]

theorem perm_zero (u : Aff V) : asPerm V u 0 = u.vec := by
  change V.ρ u.base 0 + u.vec = _
  rw [map_zero,zero_add]

def graph (c : cocycles₁ V) : G →* Aff V where
  toFun g := ⟨g,c g⟩
  map_one' := Aff.ext rfl (cocycles₁_map_one c)
  map_mul' g h := Aff.ext rfl ((mem_cocycles₁_iff _).mp c.property g h)

section
variable {I : Type} {R : Set (FreeGroup I)} (A : Rep k (PresentedGroup R))

def letters (x : I → A) (i : I) : Aff A := ⟨PresentedGroup.of i,x i⟩

def value (x : I → A) (w : FreeGroup I) := (FreeGroup.lift (letters A x) w).vec

theorem base_word (x : I → A) (w : FreeGroup I) :
    (FreeGroup.lift (letters A x) w).base = PresentedGroup.mk R w := by
  have h : (project A).comp (FreeGroup.lift (letters A x)) = PresentedGroup.mk R := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply,FreeGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun h w

theorem value_one (x : I → A) : value A x 1 = 0 := by rw [value,map_one]; rfl

theorem value_letter (x : I → A) (i : I) : value A x (FreeGroup.of i) = x i := by
  rw [value,FreeGroup.lift_apply_of]
  rfl

theorem value_mul (x : I → A) (u v : FreeGroup I) :
    value A x (u*v) = A.ρ (PresentedGroup.mk R u) (value A x v) + value A x u := by
  rw [value,map_mul,← base_word A x]
  rfl

theorem value_inv (x : I → A) (u : FreeGroup I) :
    value A x u⁻¹ = -(A.ρ (PresentedGroup.mk R u)⁻¹ (value A x u)) := by
  rw [value,map_inv,← base_word A x]
  rfl

def derivative (w : FreeGroup I) : (I → A) →ₗ[k] A where
  toFun x := value A x w
  map_add' x y := by
    induction w using FreeGroup.induction_on with
    | one => simp [value_one]
    | of i => simp [value_letter]
    | inv_of i h => rw [value_inv,value_inv,value_inv,h,map_add,neg_add]
    | mul u v h e => rw [value_mul,value_mul,value_mul,h,e,map_add]; abel
  map_smul' a x := by
    change value A (a • x) w = a • value A x w
    induction w using FreeGroup.induction_on with
    | one => simp [value_one]
    | of i => simp [value_letter]
    | inv_of i h => rw [value_inv,value_inv,h,map_smul,smul_neg]
    | mul u v h e => rw [value_mul,value_mul,h,e,map_smul,smul_add]

def equations : (I → A) →ₗ[k] (R → A) :=
  LinearMap.pi fun r => derivative A r.val

def evaluate : cocycles₁ A →ₗ[k] (I → A) where
  toFun c i := c (PresentedGroup.of i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem graph_word (c : cocycles₁ A) (w : FreeGroup I) :
    value A (evaluate A c) w = c (PresentedGroup.mk R w) := by
  have h : (graph A c).comp (PresentedGroup.mk R) = FreeGroup.lift (letters A (evaluate A c)) := by
    apply FreeGroup.ext_hom
    intro i
    rw [FreeGroup.lift_apply_of]
    rfl
  rw [value,← h]
  rfl

theorem evaluate_injective : Function.Injective (evaluate A) := by
  intro c d eq
  apply cocycles₁_ext
  intro g
  obtain ⟨w,rfl⟩ := PresentedGroup.mk_surjective R g
  rw [← graph_word,← graph_word,eq]

theorem range_evaluate : (evaluate A).range = (equations A).ker := by
  ext x
  constructor
  · rintro ⟨c,rfl⟩
    rw [LinearMap.mem_ker]
    funext r
    change value A (evaluate A c) r.val = 0
    rw [graph_word,PresentedGroup.one_of_mem r.property,cocycles₁_map_one]
  intro hx
  have rel : ∀ r ∈ R, FreeGroup.lift (letters A x) r = 1 := by
    intro r hr
    apply Aff.ext
    · exact (base_word A x r).trans (PresentedGroup.one_of_mem hr)
    exact congrFun (LinearMap.mem_ker.mp hx) ⟨r,hr⟩
  let h := PresentedGroup.toGroup rel
  have base : (project A).comp h = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro i
    rw [MonoidHom.comp_apply,show h (PresentedGroup.of i) = _ from PresentedGroup.toGroup.of rel]
    rfl
  have coc : (fun g => (h g).vec) ∈ cocycles₁ A := by
    apply (mem_cocycles₁_iff _).mpr
    intro g l
    have e : (h g).base = g := DFunLike.congr_fun base g
    rw [map_mul]
    change A.ρ (h g).base (h l).vec + (h g).vec = _
    rw [e]
  refine ⟨⟨_,coc⟩,?_⟩
  funext i
  change (PresentedGroup.toGroup rel (PresentedGroup.of i)).vec = x i
  rw [PresentedGroup.toGroup.of]
  rfl

def solutionEquiv : cocycles₁ A ≃ₗ[k] (equations A).ker :=
  (LinearEquiv.ofInjective (evaluate A) (evaluate_injective A)).trans
    (LinearEquiv.ofEq _ _ (range_evaluate A))

variable [Fintype I] [FiniteDimensional k A]

theorem cocycle_dimension :
    finrank k (equations A).range + finrank k (cocycles₁ A) =
      Fintype.card I * finrank k A := by
  rw [(solutionEquiv A).finrank_eq,LinearMap.finrank_range_add_finrank_ker,
    finrank_pi_fintype,Finset.sum_const,Finset.card_univ,smul_eq_mul]

end

def principal : V →ₗ[k] cocycles₁ V :=
  (d₀₁ V).hom.codRestrict _ (fun x => d₀₁_apply_mem_cocycles₁ (A := V) x)

theorem principal_kernel : (principal V).ker = V.ρ.invariants := by
  ext x
  rw [LinearMap.mem_ker,Subtype.ext_iff]
  change (d₀₁ V).hom x = 0 ↔ ∀ g, V.ρ g x = x
  rw [funext_iff]
  change (∀ g, V.ρ g x - x = 0) ↔ _
  simp only [sub_eq_zero]

theorem principal_range : (principal V).range = (H1π V).hom.ker := by
  ext x
  rw [LinearMap.mem_ker]
  change _ ↔ H1π V x = 0
  rw [H1π_eq_zero_iff]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y,rfl⟩
  rintro ⟨y,e⟩
  exact ⟨y,Subtype.ext e⟩

theorem cohomology_dimension [FiniteDimensional k V] [FiniteDimensional k (cocycles₁ V)] :
    finrank k (H1 V) + finrank k V =
      finrank k (cocycles₁ V) + finrank k V.ρ.invariants := by
  have e := (principal V).finrank_range_add_finrank_ker
  have t := (H1π V).hom.finrank_range_add_finrank_ker
  rw [principal_kernel,principal_range] at e
  have sur : Function.Surjective (H1π V).hom := (ModuleCat.epi_iff_surjective _).mp inferInstance
  rw [LinearMap.range_eq_top.mpr sur,finrank_top] at t
  exact (congrArg (finrank k (H1 V) + ·) e.symm).trans (by
    rw [← add_assoc,t])

section
variable {I : Type} {R : Set (FreeGroup I)} (A : Rep k (PresentedGroup R))
    [Fintype I] [FiniteDimensional k A]

theorem dimension :
    finrank k (H1 A) + finrank k A + finrank k (equations A).range =
      Fintype.card I * finrank k A + finrank k A.ρ.invariants := by
  have : FiniteDimensional k (cocycles₁ A) :=
    Module.Finite.of_injective (evaluate A) (evaluate_injective A)
  rw [cohomology_dimension,← cocycle_dimension A]
  ac_rfl

theorem two_generators (two : Fintype.card I = 2)
    (free : ∀ x : A, (∀ i : I, A.ρ (PresentedGroup.of i) x = x) → x = 0) :
    finrank k (H1 A) + finrank k (equations A).range = finrank k A := by
  have h : A.ρ.invariants = ⊥ := by
    apply bot_unique
    intro x hx
    exact free x (fun i => hx _)
  have e := dimension A
  rw [two,h,finrank_bot,add_zero,two_mul,add_right_comm] at e
  exact Nat.add_right_cancel e

end
end
end ACSP.Presentation
