import ACSP.DepthCounts

/-! # Counting one filtration for two actions related by a similitude -/
namespace ACSP.Sp.Parameter.Depth
noncomputable section

def Paired (Q : ℕ) (h h' : ℕ → ℕ) : Prop :=
  ∃ a b c : ℕ, ∀ j : ℕ, 0 < j →
    h j = a + weight Q j 0 * b + weight Q j 1 * c ∧
    h' j = a + weight Q j 0 * c + weight Q j 1 * b

variable {Q : ℕ} {h h' f f' : ℕ → ℕ}

theorem Paired.line (g : Paired Q f f') (eq : ∀ j : ℕ, 0 < j →
    h j = 1 + f j ∧ h' j = 1 + f' j) : Paired Q h h' := by
  obtain ⟨a,b,c,e⟩ := g
  refine ⟨a+1,b,c,fun j p => ?_⟩
  obtain ⟨u,v⟩ := e j p
  rw [(eq j p).1,(eq j p).2,u,v]
  constructor <;> ring

theorem Paired.piece (g : Paired Q f f') {d t : ℤ} (odd : t % 2 = 1)
    (eq : ∀ j : ℕ, 0 < j →
      h j = weight Q j d + f j ∧ h' j = weight Q j (d+t) + f' j) :
    Paired Q h h' := by
  obtain ⟨a,b,c,e⟩ := g
  have same (j : ℕ) (x y : ℤ) (v : x % 2 = y % 2) :
      weight Q j x = weight Q j y := by simp [weight,width,v]
  by_cases z : d % 2 = 0
  · refine ⟨a,b+1,c,fun j p => ?_⟩
    rw [(eq j p).1,(eq j p).2,(e j p).1,(e j p).2,
      same j d 0 (by omega),same j (d+t) 1 (by omega)]
    constructor <;> ring
  refine ⟨a,b,c+1,fun j p => ?_⟩
  rw [(eq j p).1,(eq j p).2,(e j p).1,(e j p).2,
    same j d 1 (by omega),same j (d+t) 0 (by omega)]
  constructor <;> ring

theorem Paired.equal (g : Paired Q h h') (big : 3 ≤ Q) (e : h 1 = h' 1) :
    ∃ a b : ℕ, ∀ j : ℕ, 0 < j →
      h j = a + ((Q^j-1)/2 + (Q^(j-1)-1)/2)*b := by
  obtain ⟨a,b,c,f⟩ := g
  obtain ⟨l,r⟩ := f 1 (by decide)
  rw [l,r] at e
  simp [weight,width] at e
  have eq : c = b := by omega
  subst c
  refine ⟨a,b,fun j p => ?_⟩
  rw [(f j p).1,add_mul]
  by_cases even : (j:ℤ)%2 = 0
  · simp [weight,width,even,add_assoc]
  simp [weight,width,show (j:ℤ)%2 = 1 by omega]
  ring

end
end ACSP.Sp.Parameter.Depth
