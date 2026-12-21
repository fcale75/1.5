import ACSP.HurwitzWitness

/-! # Checking a single affine orbit

The two directions of a generator are functions on natural numbers.
There is no assumption that they are inverse permutations of ℕ.
It suffices that decoding each direction gives the prescribed action.
The computation uses exactly the words defining the presented group.
-/
namespace ACSP.Hurwitz.Machine
open Words Presentation
structure Pair where
  f : ℕ → ℕ
  r : ℕ → ℕ

instance : Mul Pair := ⟨fun a b => ⟨fun x => a.f (b.f x),fun x => b.r (a.r x)⟩⟩
instance : Inv Pair := ⟨fun a => ⟨a.r,a.f⟩⟩

def pw (a : Pair) : ℕ → Pair
  | 0 => ⟨id,id⟩
  | n+1 => pw a n * a

instance : Pow Pair ℕ := ⟨pw⟩

def passes (a b : Pair) := (relations a b).all (fun q => q.f 0 == 0)

noncomputable section
variable {X : Type} (decode : ℕ → X)

structure Model where
  perm : Equiv.Perm X
  code : Pair
  forward : ∀ n, decode (code.f n) = perm (decode n)
  reverse : ∀ n, decode (code.r n) = perm⁻¹ (decode n)

instance : Mul (Model decode) where
  mul a b := {
    perm := a.perm * b.perm
    code := a.code * b.code
    forward n := (a.forward _).trans (congrArg a.perm (b.forward n))
    reverse n := by
      rw [mul_inv_rev]
      exact (b.reverse _).trans (congrArg (fun x => b.perm⁻¹ x) (a.reverse n)) }

instance : Inv (Model decode) where
  inv a := {
    perm := a.perm⁻¹
    code := a.code⁻¹
    forward := a.reverse
    reverse n := by rw [inv_inv]; exact a.forward n }

def power (a : Model decode) (n : ℕ) : Model decode where
  perm := a.perm ^ n
  code := a.code ^ n
  forward := by
    induction n with
    | zero => intro i; rw [pow_zero]; rfl
    | succ n ih =>
      intro i
      rw [pow_succ]
      exact (ih _).trans (congrArg (a.perm ^ n) (a.forward i))
  reverse := by
    induction n with
    | zero => intro i; rw [pow_zero,inv_one]; rfl
    | succ n ih =>
      intro i
      rw [pow_succ,mul_inv_rev]
      exact (a.reverse _).trans (congrArg (fun x => a.perm⁻¹ x) (ih i))

instance : Pow (Model decode) ℕ := ⟨power decode⟩

private theorem perm_mul (a b : Model decode) : (a*b).perm = a.perm*b.perm := rfl
private theorem perm_inv (a : Model decode) : (a⁻¹).perm = a.perm⁻¹ := rfl
private theorem perm_pow (a : Model decode) (n : ℕ) : (a^n).perm = a.perm^n := rfl
private theorem code_mul (a b : Model decode) : (a*b).code = a.code*b.code := rfl
private theorem code_inv (a : Model decode) : (a⁻¹).code = a.code⁻¹ := rfl
private theorem code_pow (a : Model decode) (n : ℕ) : (a^n).code = a.code^n := rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem run (a b : Model decode) (h : passes a.code b.code = true) :
    ∀ p ∈ relations a.perm b.perm, p (decode 0) = decode 0 := by
  have p : (relations a b).map Model.perm = relations a.perm b.perm := by
    simp only [relations,cusp,bracket,List.map_cons,List.map_nil,perm_mul,perm_inv,perm_pow]
  have q : (relations a b).map Model.code = relations a.code b.code := by
    simp only [relations,cusp,bracket,List.map_cons,List.map_nil,code_mul,code_inv,code_pow]
  rw [← p]
  unfold passes at h
  rw [← q,List.all_eq_true] at h
  intro e he
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
  have zero : x.code.f 0 = 0 := beq_iff_eq.mp (h _ (List.mem_map_of_mem hx))
  rw [← x.forward,zero]

variable {k : Type} [Field k] (V : Rep.{0} k H)
theorem solution (read : ℕ → V) (zero : read 0 = 0)
    (x : Gen → V) (m : Gen → Model read)
    (link : ∀ i, (m i).perm = asPerm V (letters V x i))
    (valid : passes (m false).code (m true).code = true) :
    stack V x = 0 := by
  have h := run read (m false) (m true) valid
  rw [link,link,← map_relations,zero] at h
  funext i
  rw [stack_value,← perm_zero]
  exact h _ (List.mem_map_of_mem (List.get_mem _ _))

end
end ACSP.Hurwitz.Machine
