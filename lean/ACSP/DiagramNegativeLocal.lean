import ACSP.DiagramMonomialTest

namespace ACSP.Polarization.Finiteness
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
variable {ι : Type} [DecidableEq ι]
namespace Diagram

variable [Fintype ι] {G : Type} {r : ℕ}

namespace Twist

theorem stable (o : ι) : (action k G r o).Stable (monomials negative k) := by
  intro J i hi j x hx
  change (action k G r o).move (step i j) x ∈ _
  apply test hx
  intro l _ sub
  rw [on_single]
  apply single_mem
  have b := shift_subset hi j o 1 l
  rw [one_smul] at b
  apply b
  intro z hz
  have a : 0 ≤ l.2.val z := le_of_not_gt fun h => hz (sub h)
  split <;> omega

theorem localizes (o : ι) : (action k G r o).Localizes (monomials negative k) := by
  intro J i hi j x hx
  let bound (l : G × Weight ι r) := (-l.2.val j).toNat
  let n := x.support.sup bound
  refine ⟨n,?_⟩
  apply test hx
  intro l hl sub
  rw [on_single]
  apply single_mem
  apply shift_subset hi
  intro z hz
  split
  · next e =>
      subst z
      have : (-l.2.val j).toNat ≤ n := Finset.le_sup (f := bound) hl
      omega
  · next e =>
      have h : 0 ≤ l.2.val z := le_of_not_gt fun a =>
        hz ((Finset.mem_insert.mp (sub a)).resolve_left e)
      omega

end Twist
end Diagram
end
end ACSP.Polarization.Finiteness
