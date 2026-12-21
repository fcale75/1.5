import ACSP.CechFirstComparison
import ACSP.CechProductClass

/-! # Comparing degree one on two covers using a common quotient of sections

For L → I → Q a cocycle in L has a primitive in I when I is flasque.
The primitive modulo L gives a global section of Q. Its class modulo
global sections of I is independent of the primitive and the cocycle.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (D : Atlas X s o) (S : ShortComplex X.Modules)

set_option maxHeartbeats 800000

abbrev sectionQuotient :=
  Sections p S.X₃ ⊤ ⧸ (onSections p S.g ⊤).range

def globalMap (M : X.Modules) : Sections p M ⊤ →ₗ[k] group p M D 0 where
  toFun := globalCochain p D M
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

theorem globalMap_inj (M : X.Modules) : Function.Injective (globalMap p D M) := by
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf,M.isSheaf⟩
  intro x y e
  exact F.eq_of_locally_eq' (fun J : indices D 0 => region D J.val) ⊤
    (fun _ => homOfLE le_top) (cover D) x y (congrFun e)

variable [CharP k 2]

def RelatedSection (x : firstCohomology p D S.X₁) (y : sectionQuotient p S) : Prop :=
  ∃ (c : cycles p D S.X₁) (b : group p S.X₂ D 0) (v : Sections p S.X₃ ⊤),
    (delta p D S.X₁).range.mkQ c = x ∧ (onSections p S.g ⊤).range.mkQ v = y ∧
    d p S.X₂ D 0 b = onTerms p D S.f 1 c.val ∧
    globalMap p D S.X₃ v = onTerms p D S.g 0 b

variable {p D S} {x x' : firstCohomology p D S.X₁} {y y' : sectionQuotient p S}

theorem RelatedSection.sub (h : RelatedSection p D S x y) (h' : RelatedSection p D S x' y') :
    RelatedSection p D S (x-x') (y-y') := by
  obtain ⟨c,b,v,rfl,rfl,e,f⟩ := h
  obtain ⟨c',b',v',rfl,rfl,e',f'⟩ := h'
  refine ⟨c-c',b-b',v-v',map_sub _ _ _,map_sub _ _ _,?_,?_⟩
  · rw [map_sub,e,e',Submodule.coe_sub,map_sub]
  rw [map_sub,f,f',map_sub]

theorem RelatedSection.smul (h : RelatedSection p D S x y) (a : k) :
    RelatedSection p D S (a • x) (a • y) := by
  obtain ⟨c,b,v,rfl,rfl,e,f⟩ := h
  refine ⟨a • c,a • b,a • v,map_smul _ _ _,map_smul _ _ _,?_,?_⟩
  · rw [map_smul,e,Submodule.coe_smul_of_tower,map_smul]
  rw [map_smul,f,map_smul]

theorem RelatedSection.zero_right (h : RelatedSection p D S 0 y) : y = 0 := by
  obtain ⟨c,b,v,hc,rfl,e,f⟩ := h
  obtain ⟨a,rfl⟩ := (Submodule.Quotient.mk_eq_zero _).mp hc
  have closed : d p S.X₂ D 0 (b - onTerms p D S.f 0 a) = 0 := by
    rw [map_sub,map_d,e]
    exact sub_self _
  obtain ⟨w,hw⟩ := glue p S.X₂ D _ closed
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨w,globalMap_inj p D S.X₃ ?_⟩
  have eq : globalMap p D S.X₂ w = b - onTerms p D S.f 0 a := funext hw
  trans onTerms p D S.g 0 (globalMap p D S.X₂ w)
  · exact funext fun _ => (onSections_restrict p S.g le_top w).symm
  rw [eq,map_sub,terms_zero,sub_zero,f]

theorem RelatedSection.unique (h : RelatedSection p D S x y) (h' : RelatedSection p D S x y') :
    y = y' := by
  have e := h.sub h'
  rw [sub_self] at e
  exact sub_eq_zero.mp e.zero_right

theorem RelatedSection.zero_left [Mono S.f] (h : RelatedSection p D S x 0)
    (ex : S.Exact) : x = 0 := by
  obtain ⟨c,b,v,rfl,hv,e,f⟩ := h
  obtain ⟨w,rfl⟩ := (Submodule.Quotient.mk_eq_zero _).mp hv
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  obtain ⟨a,ha⟩ := terms_complete p D S ex e (global_closed p D S.X₂ w)
    (Eq.trans (funext fun _ => onSections_restrict p S.g le_top w) f)
  exact ⟨a,Subtype.ext ha⟩

variable (p D S)

theorem related_exists [TopCat.Presheaf.IsFlasque S.X₂.presheaf]
    (x : firstCohomology p D S.X₁) : ∃ y, RelatedSection p D S x y := by
  obtain ⟨c,rfl⟩ := (delta p D S.X₁).range.mkQ_surjective x
  obtain ⟨b,hb,h⟩ := terms_primitive p D S (LinearMap.mem_ker.mp c.property)
  obtain ⟨v,hv⟩ := glue p S.X₃ D _ h
  exact ⟨_,c,b,v,rfl,rfl,hb,funext hv⟩

variable [TopCat.Presheaf.IsFlasque S.X₂.presheaf]

def sectionComparison : firstCohomology p D S.X₁ →ₗ[k] sectionQuotient p S where
  toFun x := (related_exists p D S x).choose
  map_add' x y := by
    apply sub_eq_iff_eq_add.mp
    exact ((related_exists p D S (x+y)).choose_spec.sub
      (related_exists p D S y).choose_spec).unique (by
        rw [add_sub_cancel_right]
        exact (related_exists p D S x).choose_spec)
  map_smul' a x := (related_exists p D S _).choose_spec.unique
    ((related_exists p D S x).choose_spec.smul a)

theorem sectionComparison_injective [Mono S.f] (ex : S.Exact) :
    Function.Injective (sectionComparison p D S) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have e : RelatedSection p D S x (sectionComparison p D S x) :=
    (related_exists p D S x).choose_spec
  rw [hx] at e
  exact e.zero_left ex

theorem sectionComparison_onto [Mono S.f] (ex : S.Exact)
    (onto : ∀ J : indices D 0, Function.Surjective (S.g.app (region D J.val))) :
    Function.Surjective (sectionComparison p D S) := by
  intro y
  obtain ⟨v,rfl⟩ := (onSections p S.g ⊤).range.mkQ_surjective y
  obtain ⟨b,hb⟩ := terms_onto p D S 0 onto (globalMap p D S.X₃ v)
  obtain ⟨c,hc⟩ := terms_kernel p D S ex (d p S.X₂ D 0 b) (by
    rw [← map_d,hb]
    exact global_closed p D S.X₃ v)
  have closed : d p S.X₁ D 1 c = 0 := by
    apply terms_inj p D S 2
    rw [← map_d,hc,square,map_zero]
  let z : cycles p D S.X₁ := ⟨c,LinearMap.mem_ker.mpr closed⟩
  refine ⟨(delta p D S.X₁).range.mkQ z,?_⟩
  exact (related_exists p D S _).choose_spec.unique ⟨z,b,v,rfl,rfl,hc.symm,hb.symm⟩

end
end ACSP.Inversion.ProjectivePair.Cech

