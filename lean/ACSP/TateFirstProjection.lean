import ACSP.LatticeAtTwo

/-!
# The first projection of a Tate module

Write X for the geometric points of a 2-divisible group. A compatible
sequence starting at zero is divisible by two exactly when its next
term is zero. For this direction even divisibility of X is unnecessary.
-/
namespace ACSP.TwoLines.LatticeAtTwo
noncomputable section

variable (X : Type) [AddCommGroup X]

def killedByTwo : AddSubgroup X where
  carrier := {x | x + x = 0}
  zero_mem' := zero_add _
  add_mem' := by
    intro x y hx hy
    change x + x = 0 at hx
    change y + y = 0 at hy
    change x + y + (x + y) = 0
    rw [add_add_add_comm,hx,hy,zero_add]
  neg_mem' := by
    intro x hx
    change x + x = 0 at hx
    change -x + -x = 0
    rw [← neg_add,hx,neg_zero]

def tateSequences : AddSubgroup (ℕ → X) where
  carrier := {x | x 0 = 0 ∧ ∀ n, x (n+1) + x (n+1) = x n}
  zero_mem' := ⟨rfl,fun _ => zero_add _⟩
  add_mem' := by
    intro x y hx hy
    refine ⟨(congrArg₂ (· + ·) hx.1 hy.1).trans (zero_add _),fun n => ?_⟩
    simp only [Pi.add_apply,add_add_add_comm (x (n+1)) (y (n+1)),hx.2,hy.2]
  neg_mem' := by
    intro x hx
    refine ⟨(congrArg Neg.neg hx.1).trans neg_zero,fun n => ?_⟩
    simp only [Pi.neg_apply,← neg_add,hx.2]

variable {X}

def firstPoint : tateSequences X →+ killedByTwo X where
  toFun x := ⟨x.val 1,(x.property.2 0).trans x.property.1⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem firstPoint_zero (x : tateSequences X) :
    firstPoint x = 0 ↔ ∃ y : tateSequences X, x = y + y := by
  constructor
  · intro h
    let y : tateSequences X :=
      ⟨fun n => x.val (n+1),congrArg Subtype.val h,fun n => x.property.2 (n+1)⟩
    exact ⟨y,Subtype.ext (funext fun n => (x.property.2 n).symm)⟩
  rintro ⟨y,rfl⟩
  rw [map_add]
  exact Subtype.ext (firstPoint y).property

variable {O : Type} [CommRing O] (e : (Fin 2 → O) ≃+ tateSequences X)

theorem firstPoint_eq (v w : Fin 2 → O) :
    firstPoint (e v) = firstPoint (e w) ↔ modTwo O ∘ v = modTwo O ∘ w := by
  rw [← sub_eq_zero,← map_sub,← map_sub,firstPoint_zero,funext_iff]
  simp only [Function.comp_apply,modTwo,Ideal.Quotient.eq,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y,hy⟩ i
    refine ⟨e.symm y i,?_⟩
    have eq := congrArg e.symm hy
    rw [e.symm_apply_apply,map_add] at eq
    rw [two_mul]
    exact congrFun eq i
  intro h
  choose z hz using h
  refine ⟨e z,?_⟩
  rw [← map_add]
  exact congrArg e (funext fun i => (hz i).trans (two_mul _))

end
end ACSP.TwoLines.LatticeAtTwo
