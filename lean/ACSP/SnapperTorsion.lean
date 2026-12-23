import ACSP.SnapperArbitrary
import ACSP.RiemannRochInputs

/-! # Twisting by a torsion line bundle does not change the Euler characteristic -/
namespace ACSP.Polarization.Snapper
noncomputable section
variable {B : Type} [AddCommGroup B]
set_option maxHeartbeats 1600000

open AlgebraicGeometry CategoryTheory Inversion.ProjectivePair.Cech LocalFrameMap
open Polynomial
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left] (Q : PicardSystem X.left B)

theorem progression_constant (p : Polynomial ℝ) {m : ℕ} (pos : 0 < m)
    {c : ℝ} (h : ∀ n : ℕ, p.eval ((n*m:ℕ):ℝ) = c) : p = C c := by
  apply Polynomial.eq_of_infinite_eval_eq
  have inj : Function.Injective (fun n : ℕ => ((n*m:ℕ):ℝ)) := by
    intro a b e
    exact Nat.eq_of_mul_eq_mul_right pos (Nat.cast_injective (R := ℝ) e)
  refine (Set.infinite_range_of_injective inj).mono ?_
  rintro _ ⟨n,rfl⟩
  simpa only [Set.mem_ofPred_eq,eval_C] using h n

theorem all_directions (projective : HasAmple X) (a : B) : ∃ r : ℕ,
    (delta a)^[r] (Euler.chi Q) = 0 := by
  obtain ⟨_,A,g,P,x,_,t⟩ := projective
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨h,⟨iso⟩⟩ := Q.onto _ (P.line x)
  have am : ample (Q.rep h) := ⟨A,g,P,x,⟨iso.symm⟩,t⟩
  exact arbitrary_delta X.hom (FiniteDegree.numericalDimension X) Q
    (fun b => bounded_of_finite (Finiteness.line_finite X am) (Q.line b)) h am a

theorem torsion_twist (projective : HasAmple X) (b a : B) {m : ℕ} (pos : 0 < m)
    (kill : m • a = 0) : Euler.chi Q (a+b) = Euler.chi Q b := by
  obtain ⟨r,e⟩ := all_directions Q projective a
  obtain ⟨p,hp⟩ := polynomial_of_difference (fun n => Euler.chi Q (n • a + b)) r
    (by funext n; rw [delta_along a b (Euler.chi Q),e]; rfl)
  have z := progression_constant p pos (c := (Euler.chi Q b:ℝ))
    (fun n => by rw [hp,mul_smul,kill,smul_zero,zero_add])
  have eq := hp 1
  rw [z,eval_C,one_smul] at eq
  exact_mod_cast eq.symm

end
end ACSP.Polarization.Snapper
