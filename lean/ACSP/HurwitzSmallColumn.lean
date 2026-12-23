import ACSP.HurwitzNearestCentral

/-!
# Reduction to small integral isotropic columns

For level n one may take the norms of the first two entries to be
at most 13n/16 and n/2, respectively. In particular for n ≤ 4 these
norms are at most three and two.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

theorem nat_norm {x : Q} (h : x ∈ order) : ∃ n : ℕ, normSq x = n := by
  obtain ⟨m,hm⟩ := integral_norm h
  have p : (0:ℚ) ≤ m := hm ▸ normSq_nonneg (a := x)
  have n : 0 ≤ m := by exact_mod_cast p
  exact ⟨m.toNat,by rw [hm]; exact_mod_cast (Int.toNat_of_nonneg n).symm⟩

theorem shortest {a c : Q} (ha : a ∈ order) (hc : c ∈ order)
    (P : Q → Prop) (h0 : P 0) (hp : ∀ v, P v → v ∈ order) :
    ∃ u, P u ∧ ∀ v, P v → normSq (a+u*c) ≤ normSq (a+v*c) := by
  classical
  let D := fun n : ℕ => ∃ v, P v ∧ normSq (a+v*c) = n
  have h : ∃ n, D n := by
    obtain ⟨n,e⟩ := nat_norm ha
    exact ⟨n,0,h0,by rw [zero_mul,add_zero,e]⟩
  obtain ⟨u,hu,e⟩ := Nat.find_spec h
  refine ⟨u,hu,?_⟩
  intro v hv
  obtain ⟨m,hm⟩ := nat_norm (order.add_mem ha (order.mul_mem (hp v hv) hc))
  rw [e,hm]
  exact_mod_cast (Nat.find_min' h (m := m) ⟨v,hv,hm⟩)

theorem reduce_middle (g : Linear) (hc : 0 < depth g) :
    ∃ y : Linear, project y ∈ cusp.range ∧ mat (y*g) 2 0 = mat g 2 0 ∧
      normSq (mat (y*g) 1 0) ≤ depth g / 2 := by
  obtain ⟨u,hu,h⟩ := shortest (entry g 1 0) (entry g 2 0) (· ∈ order)
    order.zero_mem (fun _ e => e)
  obtain ⟨y,hy,a,e⟩ := horizontal hu
  refine ⟨y,hy,by rw [mat_mul,e,row_preserved],?_⟩
  have f : mat (y*g) 1 0 = mat g 1 0 + u * mat g 2 0 := by
    rw [mat_mul,e]
    simp only [Matrix.mul_apply,Fin.sum_univ_succ]
    simp [T]
  rw [f]
  apply nearest_norm hc
  intro v hv
  rw [add_assoc,← add_mul]
  exact h _ (order.add_mem hu hv)

theorem reduce_top (g : Linear) (hc : 0 < depth g)
    (hb : normSq (mat g 1 0) ≤ depth g / 2) :
    ∃ y : Linear, project y ∈ cusp.range ∧ mat (y*g) 2 0 = mat g 2 0 ∧
      mat (y*g) 1 0 = mat g 1 0 ∧ normSq (mat (y*g) 0 0) ≤ 13 * depth g / 16 := by
  obtain ⟨u,hu,h⟩ := shortest (entry g 0 0) (entry g 2 0)
    (fun v => v ∈ order ∧ v + star v = 0) ⟨order.zero_mem,by simp⟩ (fun _ e => e.1)
  obtain ⟨y,hy,e⟩ := vertical hu.1 hu.2
  have c : mat (y*g) 2 0 = mat g 2 0 := by rw [mat_mul,e,row_preserved]
  have b : mat (y*g) 1 0 = mat g 1 0 := by
    rw [mat_mul,e]
    simp only [Matrix.mul_apply,Fin.sum_univ_succ]
    simp [T]
  have a : mat (y*g) 0 0 = mat g 0 0 + u * mat g 2 0 := by
    rw [mat_mul,e]
    simp only [Matrix.mul_apply,Fin.sum_univ_succ]
    simp [T]
  refine ⟨y,hy,c,b,?_⟩
  have iso := pairing (y*g) 0 0
  rw [c,b,show J 0 0 = 0 by rfl] at iso
  apply central_norm hc _ iso hb
  intro v hv pv
  rw [a,add_assoc,← add_mul]
  exact h _ ⟨order.add_mem hu.1 hv,by rw [star_add,add_add_add_comm,hu.2,pv,add_zero]⟩

theorem small_column (g : Linear) (h : 0 < depth g) :
    ∃ y : Linear, project y ∈ cusp.range ∧ mat (y*g) 2 0 = mat g 2 0 ∧
      normSq (mat (y*g) 1 0) ≤ depth g / 2 ∧
      normSq (mat (y*g) 0 0) ≤ 13 * depth g / 16 := by
  obtain ⟨u,hu,c,b⟩ := reduce_middle g h
  have d : depth (u*g) = depth g := by rw [depth,depth,c]
  obtain ⟨v,hv,hc,hb,ha⟩ := reduce_top (u*g) (d.symm ▸ h) (by rw [d]; exact b)
  refine ⟨v*u,by rw [map_mul]; exact cusp.range.mul_mem hv hu,?_⟩
  rw [mul_assoc,hc,hb]
  rw [d] at ha
  exact ⟨c,b,ha⟩


end
end ACSP.Hurwitz.Arithmetic
