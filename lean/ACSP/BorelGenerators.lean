import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Algebra.Group.Subgroup.Basic

/-! # Measurability of a homomorphism from a generating family -/
namespace ACSP.Kernel
open scoped commutatorElement
noncomputable section
variable {G E : Type} [Group G] [Group E]

open Set MeasureTheory TopologicalSpace
namespace Generation
variable [MeasurableSpace G] [MeasurableSpace E] (φ : G →* E)

/-- A simultaneous measurable parametrization of a set and the
restriction of the given homomorphism to that set. -/
def Parametrized (S : Set G) : Prop :=
  ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (f : X → G),
    range f = S ∧ Measurable f ∧ Measurable (φ ∘ f)

def differences (S : Set G) : ℕ → Set G
  | 0 => S
  | n+1 => {z | ∃ x ∈ differences S n, ∃ y ∈ differences S n, x * y⁻¹ = z}

variable {S : Set G}

omit [MeasurableSpace G] in
theorem increasing (one : 1 ∈ S) : Monotone (differences S) := by
  have mem (n) : (1:G) ∈ differences S n := by
    induction n with
    | zero => exact one
    | succ n ih => exact ⟨1,ih,1,ih,by simp⟩
  exact monotone_nat_of_le_succ fun n x hx => ⟨x,hx,1,mem n,by simp⟩

omit [MeasurableSpace G] in
theorem exhaust (one : 1 ∈ S) (gen : ∀ H : Subgroup G, S ⊆ H → H = ⊤) :
    (⋃ n, differences S n) = univ := by
  let H : Subgroup G := Subgroup.ofDiv (⋃ n, differences S n)
    ⟨1,mem_iUnion.mpr ⟨0,one⟩⟩ (by
      intro x hx y hy
      obtain ⟨m,hm⟩ := mem_iUnion.mp hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨max m n+1,x,increasing one (le_max_left _ _) hm,
        y,increasing one (le_max_right _ _) hn,rfl⟩)
  have h : H = ⊤ := gen H (fun _ hx => mem_iUnion.mpr ⟨0,hx⟩)
  change (H : Set G) = _
  rw [h,Subgroup.coe_top]

variable [MeasurableMul₂ G] [MeasurableInv G] [MeasurableMul₂ E] [MeasurableInv E]

theorem products (h : Parametrized φ S) (n : ℕ) : Parametrized φ (differences S n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨X,m,std,f,eq,mf,mφ⟩ := ih
    refine ⟨X × X,inferInstance,inferInstance,fun z => f z.1 * (f z.2)⁻¹,?_,
      (mf.comp measurable_fst).mul (mf.comp measurable_snd).inv,?_⟩
    · ext z
      rw [differences,← eq]
      constructor
      · rintro ⟨⟨x,y⟩,rfl⟩
        exact ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩
      rintro ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩
      exact ⟨(x,y),rfl⟩
    simp only [Function.comp_def,map_mul,map_inv]
    exact (mφ.comp measurable_fst).mul (mφ.comp measurable_snd).inv

variable [TopologicalSpace G] [T2Space G] [OpensMeasurableSpace G] [SecondCountableTopology G]

omit [T2Space G] in
theorem analytic (one : 1 ∈ S) (gen : ∀ H : Subgroup G, S ⊆ H → H = ⊤)
    (h : Parametrized φ S) {T : Set E} (mt : MeasurableSet T) : AnalyticSet (φ ⁻¹' T) := by
  have eq : φ ⁻¹' T = ⋃ n, differences S n ∩ (φ ⁻¹' T) := by
    rw [← iUnion_inter,exhaust one gen,univ_inter]
  rw [eq]
  apply AnalyticSet.iUnion
  intro n
  obtain ⟨X,m,std,f,he,mf,mφ⟩ := products φ h n
  rw [← he,← image_preimage_eq_range_inter]
  exact (mt.preimage mφ).analyticSet_image mf

theorem measurable_of_generators (one : 1 ∈ S) (gen : ∀ H : Subgroup G, S ⊆ H → H = ⊤)
    (h : Parametrized φ S) : Measurable φ := by
  intro T mt
  exact (analytic φ one gen h mt).measurableSet_of_compl (analytic φ one gen h mt.compl)

end Generation

end
end ACSP.Kernel

