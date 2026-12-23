import ACSP.HurwitzFiniteGeometry
import ACSP.HurwitzCoverLifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# The two presentations from the horoball covering theorem

The external input is the open horoball cover of Mark and Paupert,
Lemma 16 and Corollary 9, with the intersection criterion of Lemma 4
and Corollary 1. Use real coordinates on the quaternionic hyperbolic
plane, for instance horospherical coordinates with logarithmic height.
Only existence of the open connected sets with these properties is used.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

open ACSP.Hurwitz.Complex
open ACSP.Hurwitz.Words.Thirteen
open ACSP.Hurwitz.Words (H A B)

def HoroballCover : Prop :=
  ∃ u : ℝ, 0 < u ∧ 4 < 5*u^2 ∧ u < 1 ∧
  ∃ balls : V → Set (Fin 8 → ℝ),
    (∀ p, IsOpen (balls p)) ∧ (∀ p, IsConnected (balls p)) ∧
    (∀ x, ∃ p, x ∈ balls p) ∧
    ∀ p q, p ≠ q →
      (u^2 * (level p q : ℝ) < 4 → (balls p ∩ balls q).Nonempty) ∧
      (4 < u^2 * (level p q : ℝ) → Disjoint (balls p) (balls q))

theorem four_cover (h : HoroballCover) : Nonempty (OpenCover E (Fin 8 → ℝ)) := by
  obtain ⟨u,hu,a,b,balls,ho,hc,cov,meet⟩ := h
  refine ⟨⟨balls,ho,cov,hc,?_⟩⟩
  intro p q
  constructor
  · rintro ⟨ne,f⟩
    have g : (level p q:ℝ) ≤ 4 := by exact_mod_cast f
    refine ⟨ne,(meet p q ne).1 ?_⟩
    have k : u^2 < 1 := by nlinarith
    linarith only [k,mul_le_mul_of_nonneg_left g (sq_nonneg u)]
  rintro ⟨ne,x,hp,hq⟩
  refine ⟨ne,?_⟩
  by_contra! f
  obtain ⟨n,e⟩ := nat_level p q
  have m : 4 < n := by rw [e] at f; exact_mod_cast f
  have g : (5:ℝ) ≤ level p q := by rw [e]; exact_mod_cast (show 5 ≤ n by omega)
  have d : 4 < u^2 * (level p q:ℝ) := by
    linarith only [a,mul_le_mul_of_nonneg_left g (sq_nonneg u)]
  exact Set.disjoint_left.mp ((meet p q ne).2 d) hp hq

theorem flat_labels (h : HoroballCover) : Trivializes E Long :=
  (four_cover h).some.trivializes Long

theorem thirteen_generators (h : HoroballCover) :
    Function.Bijective (generators.realize relations_hold) :=
  arithmetic_bijective all_faces finite_geometry connected_four (flat_labels h)

theorem two_generators (h : HoroballCover) :
    ∃ e : H ≃* Projective, e A = generators.a ∧ e B = generators.b :=
  presentation_of_flat_labels (flat_labels h)


end
end ACSP.Hurwitz.Arithmetic
