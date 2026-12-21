import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.LinearAlgebra.Pi
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.NormNum

/-!
# A finite choice of functions for Lemma 4.11

Let f be a function of finite range. Suppose we can find, at each
good place, a nonconstant function of f satisfying a linear condition
preserved by fourth powers. Normalize one nonzero value to one,
minimizing the support on the finite range. Subtracting the fourth
power gives a function of smaller support, vanishing where the
original value was one. Hence the normalized function takes values
in the field of four elements, independently of the place.
-/
namespace ACSP.Balls
open Filter Polynomial
noncomputable section
variable {k I T H J : Type*} [Field k]

def Varies (b : T → k) : Prop := ∃ x y, b x ≠ b y

theorem normalized [Finite I] (W : Submodule k (I → k)) (σ : k →+* k)
    (stable : ∀ b ∈ W, σ ∘ b ∈ W) (exists_b : ∃ b ∈ W, Varies b) :
    ∃ b ∈ W, Varies b ∧ ∀ i, σ (b i) = b i := by
  classical
  let _ := Fintype.ofFinite I
  let supp := fun b : I → k => Finset.univ.filter (fun i => b i ≠ 0)
  have mem (b : I → k) (i : I) : i ∈ supp b ↔ b i ≠ 0 := by simp [supp]
  have start : ∃ n : ℕ, ∃ b ∈ W, Varies b ∧ (supp b).card = n := by
    obtain ⟨b,hb,h⟩ := exists_b
    exact ⟨_,b,hb,h,rfl⟩
  obtain ⟨b,hb,⟨x,y,hxy⟩,card⟩ := Nat.find_spec start
  have nz : ∃ i, b i ≠ 0 := by
    by_contra! zero
    exact hxy ((zero x).trans (zero y).symm)
  obtain ⟨i,hi⟩ := nz
  let c := (b i)⁻¹ • b
  have hc := W.smul_mem (b i)⁻¹ hb
  have one : c i = 1 := inv_mul_cancel₀ hi
  have var : Varies c := ⟨x,y,fun h => hxy (mul_left_cancel₀ (inv_ne_zero hi) h)⟩
  let d := σ ∘ c - c
  have hd : d ∈ W := W.sub_mem (stable c hc) hc
  have di : d i = 0 := by simp [d,one]
  have smaller : supp d ⊂ supp b := by
    constructor
    · intro u hu
      apply (mem b u).mpr
      intro z
      exact (mem d u).mp hu (by simp [d,c,z])
    · exact fun le => (mem d i).mp (le ((mem b i).mpr hi)) di
  refine ⟨c,hc,var,fun u => sub_eq_zero.mp (show d u = 0 from ?_)⟩
  by_contra du
  have hvar : Varies d := ⟨u,i,di.symm ▸ du⟩
  have bound := Nat.find_min' start (m := (supp d).card) ⟨d,hd,hvar,rfl⟩
  rw [← card] at bound
  exact (not_lt_of_ge bound) (Finset.card_lt_card smaller)

theorem finite_fixed (k : Type*) [Field k] : {z : k | z^4 = z}.Finite := by
  have nonzero : (X : k[X])^4 - X ≠ 0 := by
    intro h
    have e := congrArg natDegree (sub_eq_zero.mp h)
    simp at e
  simpa only [IsRoot.def,eval_sub,eval_pow,eval_X,sub_eq_zero] using finite_setOfPred_isRoot nonzero

variable [CharP k 2]

theorem fourth [Finite I] (W : Submodule k (I → k))
    (stable : ∀ b ∈ W, (fun i => b i ^ 4) ∈ W) (exists_b : ∃ b ∈ W, Varies b) :
    ∃ b ∈ W, Varies b ∧ ∀ i, b i ^ 4 = b i := by
  exact normalized W (iterateFrobenius k 2 2) stable exists_b

theorem finite_choice {f : T → H} (fin : (Set.range f).Finite) (L : Filter J)
    (good : J → Submodule k (T → k))
    (many : ∃ᶠ j in L, (∀ b ∈ good j, (fun x => b x ^ 4) ∈ good j) ∧
      ∃ u : H → k, u ∘ f ∈ good j ∧ Varies (u ∘ f)) :
    ∃ b : T → k, (∃ a : H → k, b = a ∘ f) ∧ Varies b ∧ (∀ x, b x ^ 4 = b x) ∧
      ∃ᶠ j in L, b ∈ good j := by
  let _ := fin.to_subtype
  let S := {z : k | z^4 = z}
  have : Finite S := (finite_fixed k).to_subtype
  let r := Set.rangeFactorization f
  let g := fun b : Set.range f → S => fun x => (b (r x)).val
  have witness : ∃ᶠ j in L, ∃ b : Set.range f → S, Varies (g b) ∧ g b ∈ good j := by
    refine many.mono ?_
    rintro j ⟨stable,u,hu,x,y,ne⟩
    let W := (good j).comap (LinearMap.funLeft k k r)
    obtain ⟨b,hb,⟨v,w,hvw⟩,eq⟩ := fourth W (fun z hz => stable (z ∘ r) hz)
      ⟨u ∘ Subtype.val,hu,r x,r y,ne⟩
    obtain ⟨v,rfl⟩ := Set.rangeFactorization_surjective v
    obtain ⟨w,rfl⟩ := Set.rangeFactorization_surjective w
    exact ⟨fun i => ⟨b i,eq i⟩,⟨v,w,hvw⟩,hb⟩
  obtain ⟨b,hb⟩ := frequently_exists.mp witness
  obtain ⟨_,var,_⟩ := hb.exists
  classical
  let a := fun y => if h : y ∈ Set.range f then (b ⟨y,h⟩).val else 0
  have same : g b = a ∘ f := by
    funext x
    rw [Function.comp_apply,show a (f x) = (b (r x)).val from dite_eq_left (Set.mem_range_self x)]
  exact ⟨g b,⟨a,same⟩,var,fun x => (b (r x)).property,hb.mono fun _ h => h.2⟩

end
end ACSP.Balls
