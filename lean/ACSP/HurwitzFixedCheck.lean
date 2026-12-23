import ACSP.HurwitzBinaryCoordinates

/-!
# A certificate for absence of fixed vectors

The two extra binary matrices recover x from (A−1)x and (B−1)x.
This identity is checked on every basis vector.
-/
namespace ACSP.Hurwitz.Machine
open Words Presentation BinaryMinor

def difference (l n m x : ℕ) := (act l m x ^^^ x) &&& (2^n-1)

def recover (d : Data) (n a b x : ℕ) :=
  act d.logWidth a (difference d.logWidth n d.a x) ^^^
    act d.logWidth b (difference d.logWidth n d.b x)

def leftInverse (d : Data) (n a b : ℕ) :=
  clean d.logWidth && (List.range n).all (fun i => recover d n a b (2^i) == 2^i)

theorem xor_mix (a b c d : ℕ) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  rw [Nat.xor_assoc,← Nat.xor_assoc b,Nat.xor_comm b c,Nat.xor_assoc c,Nat.xor_assoc]

theorem difference_add (l n m x y : ℕ) (cl : clean l = true) :
    difference l n m (x ^^^ y) = difference l n m x ^^^ difference l n m y := by
  simp only [difference,act_xor l cl,xor_mix (act l m x) (act l m y) x y,
    Nat.and_xor_distrib_right]

theorem recovery {d : Data} {n a b : ℕ} (h : leftInverse d n a b = true)
    (x : ℕ) (hx : x < 2^n) : recover d n a b x = x := by
  rw [leftInverse,Bool.and_eq_true] at h
  have cl := h.1
  have add (u v : ℕ) : recover d n a b (u ^^^ v) =
      recover d n a b u ^^^ recover d n a b v := by
    unfold recover
    rw [difference_add _ _ _ _ _ cl,difference_add _ _ _ u v cl,act_xor _ cl,act_xor _ cl,xor_mix]
  refine by_columns (fun u => recover d n a b u = u) ?_ ?_ n ?_ x hx
  · intro u v hu hv
    rw [add,hu,hv]
  · have e := add 0 0
    rwa [Nat.xor_self,Nat.xor_self] at e
  intro i hi
  exact beq_iff_eq.mp (List.all_eq_true.mp h.2 i (List.mem_range.mpr hi))

noncomputable section
open Module
variable {V : Rep.{0} F H} {n : ℕ} (b : Basis (Fin n) F V)

theorem write_vector (v : V) : ∃ x : ℕ, readBits b x = v := by
  have hv : v ∈ Submodule.span F (Set.range b) := by rw [b.span_eq]; trivial
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨_,read_power b i⟩
  | zero => exact ⟨0,linear_zero V _ (read_add b)⟩
  | add x y _ _ hx hy =>
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨j,rfl⟩ := hy
    exact ⟨_,read_add b i j⟩
  | smul t x _ hx =>
    rcases show t = 0 ∨ t = 1 from (show ∀ s : F, s = 0 ∨ s = 1 by decide +kernel) t with rfl | rfl
    · rw [zero_smul]
      exact ⟨0,linear_zero V _ (read_add b)⟩
    rwa [one_smul]

theorem trim_zero {x : ℕ} (e : readBits b x = 0) : x &&& (2^n-1) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have k := read_index b x ⟨i,hi⟩
    rw [e,map_zero] at k
    have h : x.testBit i = false := by
      cases eq : x.testBit i
      · rfl
      simp [bits,eq] at k
    simp [h]
  simp [hi]

theorem no_fixed {d : Data} {a c : ℕ} (h : leftInverse d n a c = true)
    (k : Action V d (readBits b)) (v : V) (u : V.ρ A v = v) (w : V.ρ B v = v) : v = 0 := by
  obtain ⟨z,rfl⟩ := write_vector b v
  let x := z &&& (2^n-1)
  have hx : x < 2^n := by unfold x; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by positivity)
  have t : readBits b x = readBits b z := read_trim b z
  have s : difference d.logWidth n d.a x = 0 := by
    apply trim_zero b
    rw [k.add,k.a,t,u,← k.add,Nat.xor_self,k.zero]
  have r : difference d.logWidth n d.b x = 0 := by
    apply trim_zero b
    rw [k.add,k.b,t,w,← k.add,Nat.xor_self,k.zero]
  have e := recovery h x hx
  have zero := recovery h 0 (by positivity)
  have da : difference d.logWidth n d.a 0 = 0 := by
    apply trim_zero b
    rw [k.add,k.a,k.zero,map_zero,add_zero]
  have db : difference d.logWidth n d.b 0 = 0 := by
    apply trim_zero b
    rw [k.add,k.b,k.zero,map_zero,add_zero]
  rw [recover,s,r] at e
  rw [recover,da,db] at zero
  rw [← t,← e,zero,k.zero]

end
end ACSP.Hurwitz.Machine
