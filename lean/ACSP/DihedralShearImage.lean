import ACSP.DihedralShearAxis
import ACSP.DihedralShearParameter

/-! # Recognizing the image of one elementary shear from the trace and addition -/
namespace ACSP.Sp.RankOne
open Matrix Module
open scoped Matrix
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

structure PreservesRelations {L : Type} [Fintype L] [DecidableEq L]
    (ρ : GroupSp I K →* GroupSp L K) : Prop where
  inj : Function.Injective ρ
  trace : ∀ g, (ρ g).val.trace - (1 : GroupSp L K).val.trace =
    g.val.trace - (1 : GroupSp I K).val.trace
  sum : ∀ g h l m : GroupSp I K, g.val + h.val = l.val + m.val →
    (ρ g).val + (ρ h).val = (ρ l).val + (ρ m).val

variable {L : Type} [Fintype L] [DecidableEq L]
    {ρ : GroupSp I K →* GroupSp L K}
variable (hr : PreservesRelations ρ) (i : I)

include hr in
theorem PreservesRelations.shear [CharZero K] :
    ∃ (u : Vec L K) (a : K), u ≠ 0 ∧ a ≠ 0 ∧ ρ (x i 1) = transv u a := by
  have ne : ρ (x i 1) ≠ 1 := fun e => shear_ne i (hr.inj (e.trans (map_one ρ).symm))
  have l := hr.sum _ _ _ _ (planeMinus_left (K := K) i)
  have r := hr.sum _ _ _ _ (planeMinus_right (K := K) i)
  have s := hr.sum _ _ _ _ (shear_sum i (1:K) 1)
  rw [map_mul,map_one] at l r
  rw [shear_mul,map_mul,map_one] at s
  obtain ⟨u,nz,im⟩ := shear_line (ρ (planeMinus i K)) _ ne
    (by rw [← map_mul,planeMinus_sq,map_one]) ((hr.trace _).trans (planeMinus_trace i)) l r s
  obtain ⟨a,na,e⟩ := shear_parameter _ ne nz im
  exact ⟨u,a,nz,na,e⟩

end
end ACSP.Sp.RankOne
