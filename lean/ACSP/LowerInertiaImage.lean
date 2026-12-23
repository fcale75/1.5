import ACSP.InertiaAverage
import ACSP.WildParameterDepth

/-! # The finite image of a lower ramification group -/
namespace ACSP.LocalGroups
open NumberField IsDedekindDomain Matrix LocalInertia Hermitian
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)}
local notation "K" => v.adicCompletion F
local notation "G" => GL (Fin 2) ℂ
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
attribute [local instance] LocalInertia.closureNorm LocalInertia.ultra

namespace LocalOperators
variable (P : LocalOperators v)
    (E : IntermediateField (v.adicCompletion F) (AlgebraicClosure (v.adicCompletion F)))
    (u : AlgebraicClosure (v.adicCompletion F)) (i : ℕ)

/-- Conjugation by the chosen Frobenius is compatible with its lift. -/
def intertwines : Prop :=
  ∀ g h : inertia (K), h.val = P.lift * g.val * P.lift⁻¹ →
    P.frobenius * P.inertial g * P.frobenius⁻¹ = P.inertial h

/-- Indecomposability of the Weil–Deligne representation. -/
def indecomposable : Prop :=
  ∀ A : M, A*A = A → (∀ g, Commute (P.inertial g).val A) →
    Commute P.frobenius.val A → Commute P.monodromy A → A = 0 ∨ A = 1

def lowerImage : Finset (G) :=
  ((show (Set.range P.inertial).Finite from @Set.toFinite _ _ P.finite).subset
    (Set.image_subset_range P.inertial {g : inertia (K) | g.val ∈ lowerWild E u i})).toFinset

theorem mem_lower (a : G) :
    a ∈ P.lowerImage E u i ↔ ∃ g : inertia (K), g.val ∈ lowerWild E u i ∧ P.inertial g = a :=
  Set.Finite.mem_toFinset _

theorem lower_one : 1 ∈ P.lowerImage E u i := by
  apply (P.mem_lower E u i 1).mpr
  refine ⟨1,⟨(wild (K)).one_mem,fun x _ _ => ?_⟩,map_one _⟩
  change ‖x - x‖ ≤ _
  rw [sub_self,norm_zero]
  positivity

theorem lower_mul (a : G) (ha : a ∈ P.lowerImage E u i)
    (b : G) (hb : b ∈ P.lowerImage E u i) : a*b ∈ P.lowerImage E u i := by
  obtain ⟨g,hg,rfl⟩ := (P.mem_lower E u i a).mp ha
  obtain ⟨h,hh,rfl⟩ := (P.mem_lower E u i b).mp hb
  apply (P.mem_lower E u i _).mpr
  refine ⟨g*h,⟨(wild (K)).mul_mem hg.1 hh.1,fun x hx le => ?_⟩,map_mul _ _ _⟩
  change ‖g.val (h.val x) - x‖ ≤ _
  rw [← sub_add_sub_cancel _ (g.val x) _,← map_sub]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  rw [norm_act]
  exact max_le (hh.2 x hx le) (hg.2 x hx le)

variable [IsGalois (v.adicCompletion F) E]

theorem lower_inertia (g : inertia (K)) :
    Commute (P.inertial g).val (matrixSum (P.lowerImage E u i)) := by
  apply conj_sum
  intro a ha
  obtain ⟨h,hh,rfl⟩ := (P.mem_lower E u i a).mp ha
  exact (P.mem_lower E u i _).mpr ⟨g*h*g⁻¹,lower_conjugate hh g.val,by simp⟩

theorem lower_frob (law : P.intertwines) :
    Commute P.frobenius.val (matrixSum (P.lowerImage E u i)) := by
  apply conj_sum
  intro a ha
  obtain ⟨g,hg,rfl⟩ := (P.mem_lower E u i a).mp ha
  have hh := lower_conjugate hg P.lift
  exact (P.mem_lower E u i _).mpr ⟨⟨_,wild_inertia hh.1⟩,hh,(law _ _ rfl).symm⟩

end LocalOperators
end
end ACSP.LocalGroups
