import ACSP.DihedralTransvectionGram
import ACSP.DihedralLocalBlocks

/-! # Integral lifts of all transvections on the torsion -/
namespace ACSP.Arithmetic.Dihedral.RankOne
open Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I] (τ : Equiv.Perm I)
local notation "vec" => (Fin 2 → ZMod p)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℤ_[p]
local notation "red" => (RingHom.mapMatrix (m := Fin 2) (PadicInt.toZMod (p := p)))

theorem lift_transvection (inv : Function.Involutive τ) (z : I → vec) :
    ∃ g : Matrix I I Mat,
      (∀ i j, ∑ l, (g l i).adjugate * g (τ l) j = if τ i = j then 1 else 0) ∧
      ∀ x : I → vec, residueAction g x = x + pairing τ z x • z := by
  let y : I → Fin 2 → ℤ_[p] := fun i j => ((z i j).val : ℤ_[p])
  have r (i : I) : PadicInt.toZMod ∘ y i = z i := by
    funext j
    simp [y]
  refine ⟨transvection τ y,transvection_gram τ inv y,?_⟩
  intro x
  funext i
  have h (l : I) : (red) (transvection τ y i l) *ᵥ x l =
      (if i = l then x l else 0) + area (z (τ l)) (x l) • z i := by
    rw [transvection_apply,map_add,outer_map,r,r,Matrix.add_mulVec,outer_apply]
    split <;> simp [wedge,area]
  rw [residueAction]
  simp only [h,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    Pi.add_apply,Finset.sum_apply,Pi.smul_apply,pairing,Finset.sum_smul]

end
end ACSP.Arithmetic.Dihedral.RankOne
