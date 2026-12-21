import ACSP.FourSquares

/-!
# Permuting the three entries of the quaternion norm condition

Write Represents a b c when c is a norm from (a,b).
If c = N(x) - b N(y), where N is the binary norm for a, divide
by N(y) to exchange b and c. If N(y) vanishes, c is already a
binary norm, so the new form represents every rational number.
-/
namespace ACSP.Hermitian.QuaternionModel
noncomputable section

def Represents (a b c : ℚ) : Prop :=
  ∃ r s u v : ℚ, r^2 - a*s^2 - b*(u^2 - a*v^2) = c

namespace Represents
variable {a b c d : ℚ}

theorem flip (h : Represents a b c) : Represents b a c := by
  obtain ⟨r,s,u,v,rfl⟩ := h
  exact ⟨r,u,s,v,by ring⟩

theorem exchange (h : Represents a b c) (nz : c ≠ 0) : Represents a c b := by
  obtain ⟨r,s,u,v,e⟩ := h
  by_cases h0 : u^2 - a*v^2 = 0
  · rw [h0,mul_zero,sub_zero] at e
    let l := (b-1)/(2*c)
    refine ⟨(b+1)/2,0,l*r,l*s,?_⟩
    rw [mul_pow,mul_pow,show l^2*r^2 - a*(l^2*s^2) = l^2*(r^2 - a*s^2) by ring,e]
    unfold l
    field_simp
    ring
  let t := u^2 - a*v^2
  refine ⟨(r*u - a*s*v)/t,(s*u-r*v)/t,u/t,v/t,?_⟩
  have nt : t ≠ 0 := h0
  rw [← e]
  field_simp
  unfold t
  ring

theorem mul (h : Represents a b c) (k : Represents a b d) : Represents a b (c*d) := by
  obtain ⟨r,s,u,v,rfl⟩ := h
  obtain ⟨x,y,z,w,rfl⟩ := k
  exact ⟨r*x+a*s*y+b*u*z-a*b*v*w,
    r*y+s*x+b*(v*z-u*w), r*z+a*s*w+u*x-a*v*y, r*w+s*z+v*x-u*y, by ring⟩

theorem square (a b x : ℚ) : Represents a b (x^2) := ⟨x,0,0,0,by ring⟩

theorem one (a b : ℚ) : Represents a b 1 := ⟨1,0,0,0,by ring⟩

theorem neg_right (a b : ℚ) : Represents a b (-b) := ⟨0,0,1,0,by ring⟩

theorem diff (a b x : ℚ) : Represents a b (x^2-b) := ⟨x,0,1,0,by ring⟩

theorem inv (h : Represents a b c) : Represents a b c⁻¹ := by
  obtain ⟨r,s,u,v,e⟩ := h
  refine ⟨r/c,s/c,u/c,v/c,?_⟩
  by_cases hz : c = 0
  · simp [hz]
  field_simp
  exact e

theorem cancel (h : Represents a b (c*d)) (k : Represents a b c) (nz : c ≠ 0) :
    Represents a b d := by
  simpa only [inv_mul_cancel_left₀ nz] using k.inv.mul h

theorem hamilton (t : ℚ) (ht : 0 ≤ t) : Represents (-1) (-1) t := by
  obtain ⟨a,b,c,d,e⟩ := four_squares t ht
  exact ⟨a,b,c,d,by rw [← e]; ring⟩

end Represents
end
end ACSP.Hermitian.QuaternionModel
