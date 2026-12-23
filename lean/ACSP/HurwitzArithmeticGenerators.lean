import ACSP.HurwitzIntegralGroup
import ACSP.HurwitzCuspFaithful

/-!
# Thirteen explicit generators

The matrix test checks the inverse on both sides over the rational
quaternion algebra, and integrality in the basis 1,i,j,σ.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion
open ACSP.Hurwitz.Words

def D (l m : Q) : M := !![l,0,0;0,m,0;0,0,l]
def T (b a : Q) : M := !![1,-star b,a;0,1,b;0,0,1]
def I₀ : M := !![0,0,1;0,-1,0;1,0,0]

def good (A : M) : Bool :=
  integralTest A && decide (A * adj A = 1) && decide (adj A * A = 1)

def checked (A : M) (h : good A = true) : Linear := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨⟨A,adj A,h.1.2,h.2⟩,integral_of_check A h.1.1,rfl⟩

theorem underlying (A : M) (h : good A = true) : mat (checked A h) = A := rfl

set_option maxHeartbeats 1800000 in
def lifts : Thirteen Linear :=
  ⟨checked (D 1 i) (by decide +kernel),
   checked (D 1 σ) (by decide +kernel),
   checked (D i i) (by decide +kernel),
   checked (D σ σ) (by decide +kernel),
   checked (T 1 (σ^2)) (by decide +kernel),
   checked (T i (σ^2)) (by decide +kernel),
   checked (T j (σ^2)) (by decide +kernel),
   checked (T k (σ^2)) (by decide +kernel),
   checked (T σ (σ^2)) (by decide +kernel),
   checked (T 0 i) (by decide +kernel),
   checked (T 0 j) (by decide +kernel),
   checked (T 0 k) (by decide +kernel),
   checked (I₀) (by decide +kernel)⟩

def generators : Thirteen Projective := lifts.map project

theorem triangle_sign : mat (lifts.b ^ 3 * lifts.c) = -1 := by decide +kernel

theorem involution : mat (lifts.w ^ 2) = 1 := by decide +kernel

end
end ACSP.Hurwitz.Arithmetic
