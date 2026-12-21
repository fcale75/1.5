import ACSP.AffineModelCoordinates

/-! # Polynomial change of coordinates from equality of regular functions on points -/
namespace ACSP.Arithmetic.Principal
open Levels CategoryTheory ProfiniteGrp.ProfiniteCompletion
noncomputable section

open MvPolynomial
variable {G I J : Type}

def coordinateAlgebra (x : G → I → ℚ) : Subalgebra ℚ (G → ℚ) :=
  Algebra.adjoin ℚ (Set.range (fun i g => x g i))

theorem polynomial_of_mem (x : G → I → ℚ) (f : G → ℚ) (h : f ∈ coordinateAlgebra x) :
    ∃ p : MvPolynomial I ℚ, ∀ g, f g = eval (x g) p := by
  unfold coordinateAlgebra at h
  induction h using Algebra.adjoin_induction with
  | mem f h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨X i,fun g => (eval_X _).symm⟩
  | algebraMap q => exact ⟨C q,fun g => (eval_C _).symm⟩
  | add f g _ _ h k =>
    obtain ⟨u,hu⟩ := h
    obtain ⟨v,hv⟩ := k
    exact ⟨u+v,fun a => by rw [Pi.add_apply,hu,hv,map_add]⟩
  | mul f g _ _ h k =>
    obtain ⟨u,hu⟩ := h
    obtain ⟨v,hv⟩ := k
    exact ⟨u*v,fun a => by rw [Pi.mul_apply,hu,hv,map_mul]⟩

theorem expressed_of_le {x : G → I → ℚ} {y : G → J → ℚ}
    (h : coordinateAlgebra y ≤ coordinateAlgebra x) : expressedBy x y := by
  choose p hp using fun j => polynomial_of_mem x (fun g => y g j)
    (h (Algebra.subset_adjoin ⟨j,rfl⟩))
  exact ⟨p,fun g j => hp j g⟩

end
end ACSP.Arithmetic.Principal
