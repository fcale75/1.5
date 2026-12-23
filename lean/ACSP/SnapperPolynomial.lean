import ACSP.SnapperNewton
import ACSP.SnapperGeneration
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion.ProjectivePair.Cech
noncomputable section
set_option maxHeartbeats 1600000
variable {X : Scheme.{0}} {M N L : X.Modules}

open LocalFrameMap PicardSystem
variable {k B : Type} [Field k] [AddCommGroup B] (p : X ⟶ Spec (CommRingCat.of k))
    (d : ℕ) (Q : PicardSystem X B)
variable [CompactSpace X] [AlgebraicGeometry.IsIntegral X]

omit [AlgebraicGeometry.IsIntegral X] in
theorem step_annihilates (fin : ∀ b, bounded p d (Q.rep b))
    (a : B) (m : ℕ) (gen : generated Q (m • a)) :
    ∃ r : ℕ, ∀ b : B, (fwdDiff m)^[r] (fun n => coherentEuler p d (Q.rep (n • a + b))) = 0 := by
  obtain ⟨r,hr⟩ := generated_difference p d Q fin gen
  refine ⟨r,fun b => ?_⟩
  funext n
  rw [difference_subsequence]
  have h := congrFun (hr (n • a + b)) 0
  simpa only [Pi.zero_apply,smul_smul,← add_assoc,← add_smul] using h

theorem polynomial (fin : ∀ b, bounded p d (Q.rep b)) (a : B) (amp : ample (Q.rep a))
    (b : B) : ∃ q : Polynomial ℝ, ∀ n : ℕ,
      q.eval (n:ℝ) = (coherentEuler p d (Q.rep (n • a + b)) : ℝ) := by
  obtain ⟨m,_,l,h⟩ := generate_twist Q a a amp
  rw [← succ_nsmul] at h
  obtain ⟨r,hr⟩ := step_annihilates p d Q fin a m l
  obtain ⟨s,hs⟩ := step_annihilates p d Q fin a (m+1) h
  exact polynomial_of_difference _ _ (consecutive m _ r s (hr b) (hs b))

end
end ACSP.Polarization.Snapper
