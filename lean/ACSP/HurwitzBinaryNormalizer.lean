import ACSP.HurwitzSwapConjugate

/-! # Splitting on the three planes and their interchange -/
namespace ACSP.Hurwitz.FiniteModel.Blocks
open Matrix Sp
noncomputable section
variable {F k : Type} [Field F] [Field k]
local notation "L" => SpecialLinearGroup (Fin 2) F
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F
local notation "M₆" => Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F
local notation "Triple" => L × L × L
open ProductCohomology Inflation Multiplier
open scoped Matrix
variable {E : Type} [Group E] [CharP k 2] {p : E →* GroupSp (Fin 3) F}
    (X : Multiplier.Extension p k) (two : (2:F) ≠ 0)
    (planes : ∀ f : SpecialLinearGroup (Fin 2) F →* GroupSp (Fin 3) F, Lifts p f)

include X two planes in
theorem triple_lift : Lifts p inclusion := by
  apply X.product (no_add two)
  · exact planes _
  apply X.product (no_add two)
  · exact planes _
  exact planes _

include X two planes in
set_option maxHeartbeats 1300000 in
theorem normalizer_lift [Fintype F] :
    Lifts p (enlarged (F := F)).subtype := by
  obtain ⟨s,hs⟩ := triple_lift X two planes
  obtain ⟨a,ha⟩ := X.sur (mix (w F))
  have inter (x : Triple) : s x * a = a * s (reverse x) := by
    symm
    apply X.intertwine (triple_no two) (s := s.comp reverse) (t := s)
    intro y
    rw [ha,MonoidHom.comp_apply,hs,hs,interchange]
  obtain ⟨c,hc⟩ := unsigned_conjugate two
  obtain ⟨b,hb⟩ := X.sur c
  have involution : (a*s firstSign)*(a*s firstSign) = 1 := by
    have eq : p (a*s firstSign) = p (b*s firstSign*b⁻¹) := by
      rw [map_mul,map_mul,map_mul,map_inv,ha,hb,hs,hc,mul_inv_cancel_right]
    rw [X.square_eq eq]
    calc
      _ = b * (s firstSign * s firstSign) * b⁻¹ := by group
      _ = 1 := by rw [← map_mul,sign_square,map_one,mul_one,mul_inv_cancel]
  refine Multiplier.Extension.adjoin p enlarged s a ?_ (fun x => ⟨_, inter x⟩) ?_ ?_ ?_
  · refine ⟨(reverse firstSign * firstSign)⁻¹,?_⟩
    rw [map_inv,map_mul,← mul_eq_one_iff_eq_inv]
    rw [mul_assoc a,← mul_assoc (s firstSign),inter,mul_assoc a (s (reverse firstSign)),
      ← mul_assoc] at involution
    exact involution
  · intro x y h
    apply inclusion_injective
    exact (hs _).symm.trans (h.trans (hs _))
  · intro x y
    rw [ha,hs,hs]
    exact separate x y
  intro g
  obtain ⟨x,h⟩ := cover g
  exact ⟨x,by rw [ha,hs]; exact h⟩

end
end ACSP.Hurwitz.FiniteModel.Blocks
