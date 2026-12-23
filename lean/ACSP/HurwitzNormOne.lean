import ACSP.HurwitzCuspEmbedding

/-!
# Exhaustion of the Hurwitz units

Twice the coordinates give an integral point of squared length four.
The finite check identifies it with one of the 24 units already
realized by the rotations in the presentation.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

theorem integral_norm {x : Q} (h : x ∈ order) : ∃ n : ℤ, normSq x = (n : ℚ) := by
  obtain ⟨a,b,c,d,rfl⟩ := h
  refine ⟨a^2+b^2+c^2+d^2+d*(a+b+c),?_⟩
  simp only [normSq_def',coord,Int.cast_add,Int.cast_pow,Int.cast_mul]
  ring

theorem norm_unit {x y : Q} (hx : x ∈ order) (hy : y ∈ order) (e : x*y = 1) :
    normSq x = 1 := by
  obtain ⟨m,hm⟩ := integral_norm hx
  obtain ⟨n,hn⟩ := integral_norm hy
  have eq := congrArg normSq e
  rw [map_mul,map_one,hm,hn] at eq
  have mn : m*n = 1 := by exact_mod_cast eq
  have u : IsUnit m := ⟨⟨m,n,mn,by rw [mul_comm,mn]⟩,rfl⟩
  rcases Int.isUnit_iff.mp u with a | a
  · rw [hm,a,Int.cast_one]
  have pos : 0 ≤ normSq x := normSq_nonneg
  rw [hm,a,Int.cast_neg,Int.cast_one] at pos
  linarith

def halves (a b c d : ℤ) : Q := ⟨(a:ℚ)/2,(b:ℚ)/2,(c:ℚ)/2,(d:ℚ)/2⟩

def small (x : Fin 5) : ℤ := x.val - (2 : ℤ)

set_option maxHeartbeats 2000000 in
theorem four_squares : ∀ a b c d : Fin 5,
    small a ^ 2 + small b ^ 2 + small c ^ 2 + small d ^ 2 = 4 →
    ∃ x : Bool × Fin 12, signed x = halves (small a) (small b) (small c) (small d) := by
  decide +kernel

theorem small_of_sq {a : ℤ} (h : a^2 ≤ 4) : ∃ x, small x = a := by
  have l : -2 ≤ a := by by_contra! e; nlinarith
  have u : a ≤ 2 := by by_contra! e; nlinarith
  refine ⟨⟨(a+2).toNat,by omega⟩,?_⟩
  simp only [small]
  omega

theorem signed_of_norm {x : Q} (hx : x ∈ order) (h : normSq x = 1) :
    ∃ t, signed t = x := by
  obtain ⟨a,b,c,d,rfl⟩ := hx
  have eq : coord a b c d = halves (2*a+d) (2*b+d) (2*c+d) d := by
    apply Quaternion.ext <;> simp [coord,halves] <;> ring
  rw [eq,normSq_def'] at h
  rw [eq]
  generalize 2*a+d = A, 2*b+d = B, 2*c+d = C at h ⊢
  have len : A^2+B^2+C^2+d^2 = 4 := by
    simp only [halves] at h
    have e : (A:ℚ)^2+(B:ℚ)^2+(C:ℚ)^2+(d:ℚ)^2 = 4 := by linarith
    exact_mod_cast e
  obtain ⟨u,hu⟩ := small_of_sq (a := A) (by nlinarith [sq_nonneg B,sq_nonneg C,sq_nonneg d])
  obtain ⟨v,hv⟩ := small_of_sq (a := B) (by nlinarith [sq_nonneg A,sq_nonneg C,sq_nonneg d])
  obtain ⟨w,hw⟩ := small_of_sq (a := C) (by nlinarith [sq_nonneg A,sq_nonneg B,sq_nonneg d])
  obtain ⟨s,hs⟩ := small_of_sq (a := d) (by nlinarith [sq_nonneg A,sq_nonneg B,sq_nonneg C])
  rw [← hu,← hv,← hw,← hs] at len ⊢
  exact four_squares u v w s len

theorem all_rotations {l m : Q} (hl : l ∈ order) (hm : m ∈ order)
    (a : normSq l = 1) (b : normSq m = 1) : Realizes l m := by
  obtain ⟨s,hs⟩ := signed_of_norm hl a
  obtain ⟨t,ht⟩ := signed_of_norm hm b
  have u : Both l := hs ▸ signed_both s
  have v : Both m := ht ▸ signed_both t
  have z := (u.2.mul u.1.conj).mul v.1
  rwa [star_one,mul_one,mul_one,self_mul_star,a,coe_one,one_mul] at z


end
end ACSP.Hurwitz.Arithmetic
