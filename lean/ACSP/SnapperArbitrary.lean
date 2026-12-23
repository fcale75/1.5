import ACSP.SnapperDirections
import ACSP.SnapperPolynomial

/-! # Euler characteristic in an arbitrary direction of the Picard group -/
namespace ACSP.Polarization.Snapper
noncomputable section
variable {B : Type} [AddCommGroup B]
set_option maxHeartbeats 1600000

open AlgebraicGeometry CategoryTheory Inversion.ProjectivePair.Cech LocalFrameMap
variable {X : Scheme.{0}} {k : Type} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (d : ℕ) (Q : PicardSystem X B) [CompactSpace X]
    (fin : ∀ b, bounded p d (Q.rep b))

include fin in
theorem generated_delta (a : B) (gen : generated Q a) :
    ∃ r : ℕ, (delta a)^[r] (fun b => coherentEuler p d (Q.rep b)) = 0 := by
  obtain ⟨r,h⟩ := generated_difference p d Q fin gen
  refine ⟨r,?_⟩
  funext b
  have eq := delta_along a b (fun t => coherentEuler p d (Q.rep t)) r 0
  rw [h b,zero_smul,zero_add] at eq
  exact eq.symm

variable [AlgebraicGeometry.IsIntegral X] (h : B) (amp : ample (Q.rep h))

include fin amp in
theorem arbitrary_delta (a : B) :
    ∃ r : ℕ, (delta a)^[r] (fun b => coherentEuler p d (Q.rep b)) = 0 := by
  obtain ⟨m,_,u,v⟩ := generate_twist Q h a amp
  obtain ⟨r,l⟩ := generated_delta p d Q fin _ v
  obtain ⟨s,j⟩ := generated_delta p d Q fin _ u
  have e := delta_sub _ _ _ _ _ l j
  rw [add_sub_cancel_left] at e
  exact ⟨_,e⟩

include fin amp in
theorem arbitrary_polynomial (a b : B) : ∃ q : Polynomial ℝ, ∀ n : ℕ,
    q.eval (n:ℝ) = (coherentEuler p d (Q.rep (n • a + b)) : ℝ) := by
  obtain ⟨r,e⟩ := arbitrary_delta p d Q fin h amp a
  apply polynomial_of_difference _ r
  funext n
  rw [delta_along a b (fun t => coherentEuler p d (Q.rep t)),e]
  rfl

end
end ACSP.Polarization.Snapper
