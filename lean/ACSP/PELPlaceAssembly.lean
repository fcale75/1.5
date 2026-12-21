import ACSP.PELPlaceRestriction
import ACSP.PELVariablePlace

/-! # Assembling the real polarization from its complex summands -/
namespace ACSP.Picard.Sim.PEL
open Matrix NegativeLines
open scoped ComplexConjugate Matrix
noncomputable section
local notation "ι" => Complex.I
variable {J : Type} [Fintype J]
local notation "W" => J → V
variable {K : Type} [Field K] (φ : J → K →+* ℂ)
    (c : J → Fin 3 → ℝ) (u : J → ℂ)

def assemble (D : J → V → V) (x : W) : W := fun j => D j (x j)

variable {c u} (pure : ∀ j, (u j).re = 0) (pos : ∀ j, 0 < (u j).im)

include pure pos in
theorem assemble_polarizes {D : J → V → V} (h : ∀ j, Compatible (c j) (D j)) :
    PolarizesAll φ c u (assemble D) := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · exact fun x y => funext fun j => (h j).linear.map_add (x j) (y j)
  · intro r x
    funext j
    change D j (r • x j) = r • D j (x j)
    rw [← Complex.coe_smul,← Complex.coe_smul,(h j).linear.map_smul]
  · exact fun b x => funext fun j => (h j).linear.map_smul (φ j b) (x j)
  · exact fun x => funext fun j => (h j).square (x j)
  · intro x y
    rw [sum_places c pure,sum_places c pure]
    exact Finset.sum_congr rfl fun j _ => congrArg (fun z : ℂ => 2 * (u j).im * z.im)
      ((h j).preserves (y j) (x j))
  intro x hx
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  rw [sum_places c pure]
  apply Finset.sum_pos'
  · intro i _
    by_cases z : x i = 0
    · simp [z,herm]
    exact (mul_pos (mul_pos (by norm_num) (pos i)) ((h i).positive _ z)).le
  exact ⟨j,Finset.mem_univ _,mul_pos (mul_pos (by norm_num) (pos j)) ((h j).positive _ hj)⟩

variable [DecidableEq J] {φ} (span : ScalarSpanning φ)
abbrev AllStructures (φ : J → K →+* ℂ) (c : J → Fin 3 → ℝ) (u : J → ℂ) :=
  {L : (W) → (W) // PolarizesAll φ c u L}

def extendPlace (s : J) (A : V → V) (j : J) := if j = s then A else standardI

variable (s : J) (definite : ∀ j, j ≠ s → ∀ i, 0 < c j i)

omit [Fintype J] in
include definite in
theorem extendPlace_compatible {A : V → V} (h : Compatible (c s) A) (j : J) :
    Compatible (c j) (extendPlace s A j) := by
  unfold extendPlace
  split
  · next e => exact e.symm ▸ h
  · next ne => exact standardI_compatible _ (definite j ne)

include pure pos span definite in
theorem extend_component (L : AllStructures φ c u) :
    assemble (extendPlace s (component L.val s)) = L.val := by
  funext x j
  rw [← L.property.component_apply span j x]
  change extendPlace s (component L.val s) j (x j) = _
  by_cases e : j = s
  · simp [extendPlace,e]
  simp only [extendPlace,e,↓reduceIte,definite_unique _ (definite j e)
    (L.property.restrict_place pure pos span j)]

def atVariablePlace (pure : ∀ j, (u j).re = 0) (pos : ∀ j, 0 < (u j).im)
    (span : ScalarSpanning φ) (s : J) (definite : ∀ j, j ≠ s → ∀ i, 0 < c j i) :
    AllStructures φ c u ≃ₜ {A : V → V // Compatible (c s) A} where
  toFun L := ⟨_,L.property.restrict_place pure pos span s⟩
  invFun A := ⟨_,assemble_polarizes φ pure pos (extendPlace_compatible s definite A.property)⟩
  left_inv L := Subtype.ext (extend_component pure pos span s definite L)
  right_inv A := Subtype.ext (funext fun x => by simp [component,assemble,extendPlace])
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro x
    have h : Continuous (fun L : AllStructures φ c u => L.val (Pi.single s x)) :=
      (continuous_apply (Pi.single s x : W)).comp continuous_subtype_val
    exact (continuous_apply s).comp h
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro x
    apply continuous_pi
    intro j
    by_cases e : j = s
    · simp only [assemble,extendPlace,e,↓reduceIte]
      exact (continuous_apply _).comp continuous_subtype_val
    · simp only [assemble,extendPlace,e,↓reduceIte]
      exact continuous_const

end
end ACSP.Picard.Sim.PEL
