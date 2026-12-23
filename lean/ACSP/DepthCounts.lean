import ACSP.DepthValuation

/-! # The three constants in an odd tower -/
namespace ACSP.Sp.Parameter.Depth
noncomputable section

def weight (Q j : ℕ) (d : ℤ) := (Q ^ width j d - 1) / 2

def Counts (Q : ℕ) (h : ℕ → ℕ) : Prop :=
  ∃ a b₀ b₁ : ℕ, ∀ j : ℕ, 0 < j →
    h j = a + weight Q j 0 * b₀ + weight Q j 1 * b₁

variable {Q : ℕ} {h f : ℕ → ℕ}

theorem Counts.trivial (a : ℕ) (eq : ∀ j : ℕ, 0 < j → h j = a) : Counts Q h :=
  ⟨a,0,0,fun j p => by simpa using eq j p⟩

theorem Counts.line (g : Counts Q f) (eq : ∀ j : ℕ, 0 < j → h j = 1 + f j) :
    Counts Q h := by
  obtain ⟨a,b,c,e⟩ := g
  refine ⟨a+1,b,c,fun j p => ?_⟩
  rw [eq _ p,e _ p]
  omega

theorem Counts.piece (g : Counts Q f) (d : ℤ)
    (eq : ∀ j : ℕ, 0 < j → h j = weight Q j d + f j) : Counts Q h := by
  obtain ⟨a,b,c,e⟩ := g
  by_cases z : d % 2 = 0
  · refine ⟨a,b+1,c,fun j p => ?_⟩
    have w : width j d = width j 0 := by simp [width,z]
    rw [eq _ p,e _ p,show weight Q j d = weight Q j 0 by rw [weight,weight,w]]
    ring
  refine ⟨a,b,c+1,fun j p => ?_⟩
  have w : width j d = width j 1 := by simp [width,show d % 2 = 1 by omega]
  rw [eq _ p,e _ p,show weight Q j d = weight Q j 1 by rw [weight,weight,w]]
  ring

theorem weight_positive (big : 3 ≤ Q) (d : ℤ) : 0 < weight Q 2 d := by
  unfold weight width
  split
  · have : 3^2 ≤ Q^2 := Nat.pow_le_pow_left big 2
    omega
  simp only [show (2:ℕ)-1 = 1 by decide,pow_one]
  omega

theorem Counts.formula (g : Counts Q h) :
    ∃ (a : ℕ) (b : ℕ → ℕ), ∀ j : ℕ, 0 < j →
    h j = a + (Q^j-1)/2*b (j%2) + (Q^(j-1)-1)/2*b ((j-1)%2) := by
  obtain ⟨a,x,y,e⟩ := g
  refine ⟨a,fun z => if z = 0 then x else y,fun j p => ?_⟩
  rw [e j p]
  by_cases m : j%2 = 0
  · simp [weight,width,show (j:ℤ)%2 = 0 by omega,m,show (j-1)%2 = 1 by omega]
  simp [weight,width,show (j:ℤ)%2 = 1 by omega,m,show (j-1)%2 = 0 by omega,add_right_comm]

end
end ACSP.Sp.Parameter.Depth
