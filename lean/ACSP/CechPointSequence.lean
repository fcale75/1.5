import ACSP.CechSectionNaturality
import ACSP.EvaluationClass

/-! # Cohomology of the kernel of evaluation at one point

The quotient is supported at the origin. Only the distinguished
chart contains it. Lifting its unit on that chart suffices to
define the connecting map on global sections.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {D : Atlas X s o} {S : ShortComplex X.Modules}

set_option maxHeartbeats 800000

/-- The intended sequence is I₀ L → L → k₀. -/
structure PointSequence (p : X ⟶ Spec (CommRingCat.of k)) (D : Atlas X s o)
    (S : ShortComplex X.Modules) where
  ex : S.ShortExact
  vanish : Subsingleton Γ(S.X₂,⊤)
  trivialize : k ≃ₗ[k] Sections p S.X₃ ⊤
  away : ∀ U : X.Opens, o ∉ U → Subsingleton Γ(S.X₃,U)
  unit : ∃ b : term p S.X₂ D {o}, onSections p S.g (region D {o}) b =
    restrict p S.X₃ (show region D {o} ≤ ⊤ from le_top) (trivialize 1)

namespace PointSequence
variable (A : PointSequence p D S)

theorem origin_only {n : ℕ} (J : indices D n) (h : o ∈ region D J.val) :
    J.val = {o} := by
  have sub : J.val ⊆ ({o} : Finset X) := by
    intro i hi
    exact Finset.mem_singleton.mpr ((D.unique i).mp
      ((iInf_le (fun j : J.val => D.U j.val) ⟨i,hi⟩ : region D J.val ≤ D.U i) h))
  exact Finset.eq_of_subset_of_card_le sub (by rw [J.property.2,Finset.card_singleton]; omega)

include A in
theorem no_intersections : Subsingleton (group p S.X₃ D 1) := by
  constructor
  intro x y
  funext J
  apply (A.away (region D J.val) _).elim
  intro h
  have e := J.property.2
  rw [origin_only J h,Finset.card_singleton] at e
  contradiction

theorem lift_global (c : k) : ∃ b : group p S.X₂ D 0,
    globalMap p D S.X₃ (A.trivialize c) = onTerms p D S.g 0 b := by
  obtain ⟨x,hx⟩ := A.unit
  refine ⟨c • single x,?_⟩
  have h : globalMap p D S.X₃ (A.trivialize 1) = onTerms p D S.g 0 (single x) := by
    funext J
    by_cases mem : o ∈ region D J.val
    · have e : J = originIndex D := Subtype.ext (origin_only J mem)
      subst J
      change restrict p S.X₃ (show region D {o} ≤ ⊤ from le_top) (A.trivialize 1) =
        onSections p S.g (region D {o}) (single x (originIndex D))
      simpa [single] using hx.symm
    exact (A.away _ mem).elim _ _
  rw [map_smul,← h,← map_smul,← map_smul,smul_eq_mul,mul_one]

def sectionClass : k →ₗ[k] sectionQuotient p S :=
  (onSections p S.g ⊤).range.mkQ.comp A.trivialize.toLinearMap

theorem sectionClass_injective : Function.Injective A.sectionClass := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c h
  obtain ⟨v,hv⟩ := (Submodule.Quotient.mk_eq_zero (onSections p S.g ⊤).range).mp
    (show (onSections p S.g ⊤).range.mkQ (A.trivialize c) = 0 from h)
  apply A.trivialize.injective
  rw [← hv,A.vanish.elim v 0,map_zero,map_zero]

variable [CharP k 2]

theorem exists_lift (c : k) :
    ∃ x, RelatedSection p D S x (A.sectionClass c) := by
  have : Mono S.f := A.ex.mono_f
  obtain ⟨b,hb⟩ := A.lift_global c
  obtain ⟨y,hy⟩ := terms_kernel p D S A.ex.exact (d p S.X₂ D 0 b) (by
    rw [← map_d,← hb]
    exact global_closed p D S.X₃ (A.trivialize c))
  have closed : d p S.X₁ D 1 y = 0 := by
    apply terms_inj p D S 2
    rw [← map_d,hy,square,map_zero]
  let z : cycles p D S.X₁ := ⟨y,LinearMap.mem_ker.mpr closed⟩
  exact ⟨_,z,b,A.trivialize c,rfl,rfl,hy.symm,hb⟩

include A in
theorem unique_lift {x x' : firstCohomology p D S.X₁} {y : sectionQuotient p S}
    (h : RelatedSection p D S x y) (h' : RelatedSection p D S x' y) : x = x' := by
  have : Mono S.f := A.ex.mono_f
  have e := h.sub h'
  rw [sub_self] at e
  exact sub_eq_zero.mp (e.zero_left A.ex.exact)

def connect : k →ₗ[k] firstCohomology p D S.X₁ where
  toFun c := (A.exists_lift c).choose
  map_add' a b := by
    apply sub_eq_iff_eq_add.mp
    apply A.unique_lift ((A.exists_lift (a+b)).choose_spec.sub (A.exists_lift b).choose_spec)
    rw [← map_sub,add_sub_cancel_right]
    exact (A.exists_lift a).choose_spec
  map_smul' a b := by
    apply A.unique_lift (A.exists_lift (a • b)).choose_spec
    rw [map_smul]
    exact (A.exists_lift b).choose_spec.smul a

theorem related (c : k) : RelatedSection p D S (A.connect c) (A.sectionClass c) :=
  (A.exists_lift c).choose_spec

end PointSequence

end
end ACSP.Inversion.ProjectivePair.Cech

