import ACSP.HurwitzRotations

/-!
# The presentation with a cusp stabilizer and an involution

Order the generators as in the relation list, with the inversion last.
Here p, q and k denote the three vertical translations.
-/
namespace ACSP.Hurwitz.Words
noncomputable section
variable {G D : Type} [Group G] [Group D]

structure Thirteen (G : Type) where
  i : G
  r : G
  u : G
  c : G
  t : G
  ti : G
  tj : G
  tk : G
  ts : G
  p : G
  q : G
  k : G
  w : G

namespace Thirteen
variable (x : Thirteen G)

def d := x.c⁻¹ * x.u * x.r⁻¹
def a := x.w * x.d
def b := x.w * x.t * x.r ^ 2

def short := cusp x.i x.r x.u x.c x.t x.ti x.tj x.tk x.ts x.p x.q x.k

def full : List G :=
  x.w ^ 2 :: bracket x.w x.d :: x.b ^ 3 * x.c ::
  x.i * x.t * x.i⁻¹ * x.ti⁻¹ :: x.r * x.t * x.r⁻¹ * x.ts⁻¹ ::
  x.c * x.p * x.c⁻¹ * x.q⁻¹ :: x.c * x.q * x.c⁻¹ * x.k⁻¹ :: x.short

def Valid := ∀ g ∈ x.full, g = 1

theorem count : x.full.length = 75 := rfl

theorem bracket_comm (m n : G) : bracket m n = 1 ↔ Commute m n := by
  rw [bracket,show m⁻¹ * n⁻¹ * m * n = (n*m)⁻¹ * (m*n) by group,inv_mul_eq_one]
  exact eq_comm

theorem decompose :
    x.Valid ↔ x.w ^ 2 = 1 ∧ Commute x.w x.d ∧ x.b ^ 3 = x.c⁻¹ ∧
      x.i * x.t * x.i⁻¹ = x.ti ∧ x.r * x.t * x.r⁻¹ = x.ts ∧
      x.c * x.p * x.c⁻¹ = x.q ∧ x.c * x.q * x.c⁻¹ = x.k ∧
      ∀ g ∈ x.short, g = 1 := by
  simp only [Valid,full,List.forall_mem_cons,bracket_comm,mul_eq_one_iff_eq_inv,inv_inv]

def expand (A B : G) : Thirteen G :=
  let w := A ^ 3
  let d := A ^ 4
  let c := B⁻¹ ^ 3
  let i := d⁻¹ * c⁻¹ * d * c⁻¹ * d * c⁻¹ * d⁻¹
  let r := d⁻¹ * c * d * c * d⁻¹
  let u := d * c⁻¹ * d⁻¹ * c
  let t := w * B * r⁻¹ ^ 2
  let j := c * i * c⁻¹
  let l := c * j * c⁻¹
  let p := i ^ 2 * t * i⁻¹ ^ 2 * t * (u * t * u⁻¹ * t⁻¹)
  let q := c * p * c⁻¹
  ⟨i,r,u,c,t,i*t*i⁻¹,j*t*j⁻¹,l*t*l⁻¹,r*t*r⁻¹,p,q,c*q*c⁻¹,w⟩

theorem split_pair (A B : G) :
    (∀ g ∈ relations A B, g = 1) ↔ A ^ 6 = 1 ∧ (expand A B).d = A ^ 4 ∧
      ∀ g ∈ (expand A B).short, g = 1 := by
  change (∀ g ∈ A ^ 6 :: (expand A B).d * (A ^ 4)⁻¹ :: (expand A B).short, g = 1) ↔ _
  rw [List.forall_mem_cons,List.forall_mem_cons,mul_inv_eq_one]

theorem from_pair (A B : G) (h : ∀ g ∈ relations A B, g = 1) :
    (expand A B).Valid ∧ (expand A B).a = A ∧ (expand A B).b = B := by
  obtain ⟨six,hd,rest⟩ := (split_pair A B).mp h
  let y := expand A B
  have w2 : y.w ^ 2 = 1 := by change (A ^ 3) ^ 2 = 1; rw [← pow_mul]; exact six
  have ha : y.a = A := by
    rw [a,show y.d = A ^ 4 from hd]
    change A ^ 3 * A ^ 4 = A
    rw [← pow_add,show 3 + 4 = 6 + 1 by decide,pow_succ,six,one_mul]
  have hb : y.b = B := by
    change y.w * (y.w * B * y.r⁻¹ ^ 2) * y.r ^ 2 = B
    rw [← mul_assoc,← mul_assoc,← sq,w2,one_mul,inv_pow,mul_assoc,inv_mul_cancel,mul_one]
  refine ⟨(decompose y).mpr ⟨w2,?_,?_,rfl,rfl,rfl,rfl,rest⟩,ha,hb⟩
  · rw [show y.d = A ^ 4 from hd]
    exact ((Commute.refl A).pow_left 3).pow_right 4
  · rw [hb]
    change B ^ 3 = (B⁻¹ ^ 3)⁻¹
    rw [inv_pow,inv_inv]

end Thirteen

end
end ACSP.Hurwitz.Words
