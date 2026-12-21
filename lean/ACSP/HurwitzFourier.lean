import ACSP.FiniteFourier
import ACSP.CoordinateWeyl
import ACSP.WeilInversion

/-! # Partial Fourier transforms in the finite Weil representation

The coordinates are indexed by Fin 3. Over a coefficient field of
characteristic two the cardinality of the odd field is one as a scalar.
-/
namespace ACSP.Hurwitz
open Finset
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

theorem paired_sum (two : (2 : F) ≠ 0) (f : F → k)
    (pair : ∀ x ≠ 0, f x + f (-x) = 1) :
    (∑ x, f x) = f 0 + (((Fintype.card F - 1) / 2 : ℕ) : k) := by
  classical
  let e := Fintype.equivFin F
  let P := univ.filter (fun x => e x < e (-x))
  have mem (x : F) : x ∈ P ↔ e x < e (-x) := by simp [P]
  have disj : Disjoint P (P.image Neg.neg) := by
    rw [disjoint_left]
    intro x hx h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    rw [mem,neg_neg] at hx
    exact hx.not_ge (mem y |>.mp hy).le
  have eq : univ.erase (0 : F) = P ∪ P.image Neg.neg := by
    ext x
    rw [mem_erase,and_iff_left (mem_univ x),mem_union,mem,mem_image]
    constructor
    · intro nx
      rcases lt_trichotomy (e x) (e (-x)) with h|h|h
      · exact Or.inl h
      · have z : 2*x = 0 := by rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp (e.injective h).symm
        exact False.elim (mul_ne_zero two nx z)
      · exact Or.inr ⟨-x,(mem _).mpr (by rw [neg_neg]; exact h),neg_neg _⟩
    · rintro (h|⟨y,h,rfl⟩) hx
      · simp [hx] at h
      · rw [neg_eq_zero] at hx
        simp [mem,hx] at h
  have size := congrArg Finset.card eq
  rw [card_erase_of_mem (mem_univ _),card_univ,card_union_of_disjoint disj,
    card_image_of_injective _ neg_injective] at size
  rw [← add_sum_erase _ f (mem_univ 0),eq,sum_union disj,
    sum_image (fun _ _ _ _ h => neg_injective h),← sum_add_distrib]
  have h : ∀ x ∈ P, f x + f (-x) = 1 := by
    intro x hx
    apply pair x
    rintro rfl
    simp [mem] at hx
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul,mul_one,show (Fintype.card F - 1) / 2 = P.card by omega]

abbrev Space (F : Type) := Fin 3 → F
variable (ψ : F → kˣ)

def partialFourier (i : Fin 3) (f : Space F → k) (x : Space F) : k :=
  Residue.fourier ψ (fun t => f (Function.update x i t)) (x i)

variable (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (nt : ∃ y, ψ y ≠ 1)

include add in
theorem partial_zero (i : Fin 3) (f : Space F → k) :
    partialFourier ψ i f 0 = ∑ t, f (Function.update 0 i t) := by
  have z : ψ 0 = 1 := mul_left_cancel (a := ψ 0) (by rw [← add,zero_add,mul_one])
  simp [partialFourier,Residue.fourier,z]

include add nt in
theorem partial_square [CharP k 2] (odd : Odd (Fintype.card F)) (i : Fin 3)
    (f : Space F → k) (x : Space F) :
    partialFourier ψ i (partialFourier ψ i f) x = f (Function.update x i (-x i)) := by
  have one : (Fintype.card F : k) = 1 := by
    obtain ⟨m,h⟩ := odd
    rw [h,Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero k 2,zero_mul,zero_add,
      Nat.cast_one]
  have h := Residue.inversion ψ add nt (fun a => f (Function.update x i a)) (-x i)
  rw [one,one_smul] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro t _
  simp only [partialFourier,Function.update_self,Function.update_idem,mul_neg,mul_comm (x i)]

end
end ACSP.Hurwitz

/-! # The central value of a lift of the evaluation cocycle

Take representatives in Ω of a cocycle with values in Ω/S.
Changing a representative by an element of S changes neither
its value at zero nor the sum of the values at x and -x.
-/
namespace ACSP.Hurwitz
noncomputable section
variable {F k G : Type} [Field F] [Field k] [Group G]

abbrev Functions (F k : Type) := Space F → k

def S (F k : Type) [Field F] [Field k] : Submodule k (Functions F k) where
  carrier := {f | f 0 = 0 ∧ ∀ x, f x = f (-x)}
  zero_mem' := ⟨rfl,fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨a,b⟩ ⟨c,d⟩
    exact ⟨by simp [a,c],fun x => by simp only [Pi.add_apply,b x,d x]⟩
  smul_mem' := by
    rintro a f ⟨h,e⟩
    exact ⟨by simp [h],fun x => by simp only [Pi.smul_apply,e x]⟩

open scoped Classical in
def delta (F k : Type) [Field F] [Field k] : Functions F k :=
  fun x => if x = 0 then 1 else 0

variable {ρ : G →* Functions F k ≃ₗ[k] Functions F k}

/-- Representatives of a lift through Ω/S → S, with the map
induced by 1 + [-I]. -/
structure Lift (ρ : G →* Functions F k ≃ₗ[k] Functions F k) where
  u : G → Functions F k
  cocycle : ∀ g h, u (g*h) - (u g + ρ g (u h)) ∈ S F k
  image : ∀ g x, u g x + u g (-x) = ρ g (delta F k) x - delta F k x

namespace Lift
variable (L : Lift ρ)

theorem at_zero (g h : G) :
    L.u (g*h) 0 = L.u g 0 + ρ g (L.u h) 0 :=
  sub_eq_zero.mp (L.cocycle g h).1

variable [CharP k 2]

theorem linear_square (g : G) (fix : ∀ f, ρ g f 0 = f 0)
    (mass : ρ g (delta F k) = delta F k) : L.u (g^2) ∈ S F k := by
  constructor
  · rw [sq,L.at_zero,fix,CharTwo.add_self_eq_zero]
  intro x
  have h := L.image (g^2) x
  rw [sq,map_mul,LinearEquiv.mul_apply,mass,mass,sub_self] at h
  rw [sq]
  exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)

variable [Fintype F] {ψ : F → kˣ}
    (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (nt : ∃ t, ψ t ≠ 1)
    (odd : Odd (Fintype.card F)) (two : (2 : F) ≠ 0)
    {w : Fin 3 → G} (act : ∀ i f, ρ (w i) f = partialFourier ψ i f)

include add act in
omit [CharP k 2] in
theorem axis_pair (i : Fin 3) (t : F) (nz : t ≠ 0) :
    L.u (w i) (Function.update (0 : Space F) i t) + L.u (w i) (-Function.update (0 : Space F) i t) = 1 := by
  classical
  have z (a : F) : Function.update (0 : Space F) i a = 0 ↔ a = 0 := by
    constructor
    · intro h
      simpa using congrFun h i
    · rintro rfl
      exact Function.update_eq_self _ _
  have h : ψ 0 = 1 := mul_left_cancel (a := ψ 0) (by rw [← add,zero_add,mul_one])
  rw [L.image,act]
  simp [partialFourier,Residue.fourier,delta,z,nz,h]

include add act two in
theorem axis_square (i : Fin 3) :
    L.u (w i ^ 2) 0 = (((Fintype.card F - 1) / 2 : ℕ) : k) := by
  rw [sq,L.at_zero,act,partial_zero ψ add]
  have e := paired_sum two (fun a => L.u (w i) (Function.update 0 i a)) (by
    intro a ha
    have eq : Function.update (0 : Space F) i (-a) = -Function.update (0 : Space F) i a := by
      funext j
      by_cases h : j = i <;> simp [h]
    rw [eq]
    exact L.axis_pair add act i a ha)
  rw [e]
  have eq : Function.update (0 : Space F) i 0 = 0 := Function.update_eq_self _ _
  rw [eq,← add_assoc,CharTwo.add_self_eq_zero,zero_add]

include add nt odd act two in
theorem central_value (c : G) (center : c = w 0 ^ 2 * w 1 ^ 2 * w 2 ^ 2) :
    L.u c 0 = 3 * (((Fintype.card F - 1) / 2 : ℕ) : k) := by
  have fix (i : Fin 3) (f : Functions F k) : ρ (w i ^ 2) f 0 = f 0 := by
    rw [sq,map_mul,LinearEquiv.mul_apply,act,act,partial_square ψ add nt odd]
    simp
  rw [center,mul_assoc,L.at_zero,fix,L.at_zero,fix,L.axis_square add two act,
    L.axis_square add two act,L.axis_square add two act]
  ring

include add nt odd act two in
theorem no_descent (c : G) (center : c = w 0 ^ 2 * w 1 ^ 2 * w 2 ^ 2)
    (parity : Odd ((Fintype.card F - 1) / 2)) : L.u c ∉ S F k := by
  intro h
  have e := L.central_value add nt odd two act c center
  obtain ⟨n,hn⟩ := parity
  rw [h.1,hn,Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero k 2,zero_mul,zero_add,
    Nat.cast_one,mul_one] at e
  have three : (3 : k) = 1 := by
    rw [show (3 : k) = (2 : k) + 1 by ring,show (2 : k) = 0 by
      simpa using CharP.cast_eq_zero k 2,zero_add]
  exact zero_ne_one (e.trans three)

end Lift
end
end ACSP.Hurwitz

/-! # The obstruction at 3 and descent at 5 in Sp₆ -/
namespace ACSP.Hurwitz
open Matrix Sp Sp.Parameter
open scoped Matrix
noncomputable section
variable {F k : Type} [Field F] [Field k]

theorem exchange_pair (i : Fin 3) (x : Vec (Fin 3) F) (j : Fin 3) :
    act (exchange F i) x (.inl j) = (if j = i then -x (.inr j) else x (.inl j)) ∧
    act (exchange F i) x (.inr j) = (if j = i then x (.inl j) else x (.inr j)) := by
  obtain ⟨a,b,rfl⟩ := Sp.split x
  unfold act
  rw [exchange_matrix,fromBlocks_mulVec]
  simp only [sub_mulVec,one_mulVec,neg_mulVec,single_mulVec]
  by_cases h : j = i <;> simp [h]

theorem exchange_square (i : Fin 3) (x : Vec (Fin 3) F) (j : Fin 3) :
    act (exchange F i ^ 2) x (.inl j) = (if j = i then -x (.inl j) else x (.inl j)) ∧
    act (exchange F i ^ 2) x (.inr j) = (if j = i then -x (.inr j) else x (.inr j)) := by
  rw [sq,act_mul]
  simp only [(exchange_pair i _ j).1,(exchange_pair i _ j).2]
  split <;> simp

theorem center_product (F : Type) [Field F] :
    negation = exchange F 0 ^ 2 * exchange F 1 ^ 2 * exchange F 2 ^ 2 := by
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro j
  change act negation (basis F j) = act (_ * _) (basis F j)
  rw [negation_act,act_mul,act_mul]
  funext x
  rcases x with i|i <;> fin_cases i <;>
    simp only [Pi.neg_apply,(exchange_square _ _ _).1,(exchange_square _ _ _).2] <;> simp

variable [CharP k 2]
    {ρ : GroupSp (Fin 3) F →* Functions F k ≃ₗ[k] Functions F k}

theorem lift_at_three {ρ : GroupSp (Fin 3) (ZMod 3) →*
      Functions (ZMod 3) k ≃ₗ[k] Functions (ZMod 3) k}
    {ψ : ZMod 3 → kˣ} (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (nt : ∃ t, ψ t ≠ 1)
    (act : ∀ i f, ρ (exchange (ZMod 3) i) f = partialFourier ψ i f)
    (L : Lift ρ) : L.u negation ∉ S (ZMod 3) k := by
  apply L.no_descent add nt _ (by decide) act _ (center_product _)
  · rw [ZMod.card]; exact ⟨0,rfl⟩
  · rw [ZMod.card]; exact ⟨1,rfl⟩

def dilation (c : Fˣ) : GroupSp (Fin 3) F :=
  levi (GeneralLinearGroup.scalar (Fin 3) c)

theorem dilation_square (c : Fˣ) (hc : c ^ 2 = -1) : dilation c ^ 2 = negation := by
  rw [dilation,← map_pow,← map_pow,hc,negation]
  congr 1
  apply Units.ext
  change Matrix.scalar (Fin 3) (-1 : F) = -1
  ext i j
  by_cases h : i = j <;> simp [h]

theorem lift_at_square (c : Fˣ) (hc : c ^ 2 = -1)
    (act : ∀ f x, ρ (dilation c) f x = f (c.val • x)) (L : Lift ρ) :
    L.u negation ∈ S F k := by
  rw [← dilation_square c hc]
  apply L.linear_square
  · intro f
    rw [act,smul_zero]
  funext x
  rw [act]
  have eq : c.val • x = 0 ↔ x = 0 := by
    exact ⟨fun e => smul_right_injective (Space F) c.ne_zero (e.trans (smul_zero _).symm),
      fun e => by rw [e,smul_zero]⟩
  unfold delta
  split <;> split <;> first | rfl | tauto

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def twoUnit : (ZMod 5)ˣ := Units.mk0 (2 : ZMod 5) (by decide)

theorem lift_at_five {ρ : GroupSp (Fin 3) (ZMod 5) →*
      Functions (ZMod 5) k ≃ₗ[k] Functions (ZMod 5) k}
    (act : ∀ f x, ρ (dilation twoUnit) f x = f ((2 : ZMod 5) • x)) (L : Lift ρ) :
    L.u negation ∈ S (ZMod 5) k :=
  lift_at_square twoUnit (by decide) act L

end
end ACSP.Hurwitz
