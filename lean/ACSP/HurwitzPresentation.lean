import ACSP.PresentationCohomology
import Mathlib.Tactic.Group
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Data.ZMod.Basic

/-!
# The two-generator Hurwitz presentation

The two extra relations come first. The following 68 occur in the
order of hurwitz-two-generator.m, dropping the four defining identities
at cusp indices 41, 49, 70 and 71. Use the commutator convention of
the presentation.
-/
namespace ACSP.Hurwitz.Words
noncomputable section
variable {G D : Type} [Group G] [Group D]

section
variable {X : Type} [Mul X] [Inv X] [Pow X ℕ]

def bracket (x y : X) := x⁻¹ * y⁻¹ * x * y

def cusp (Ri Rsig Ci Csig T1 Ti Tj Tk Tsig Tvi Tvj Tvk : X) : List X :=
  [Ri ^ 4,
   Ri ^ 2 * Rsig⁻¹ ^ 3,
   (Ri * Rsig) ^ 3,
   Ri⁻¹ * Rsig * Ri⁻¹ * Rsig * Ri⁻¹ * Rsig⁻¹ ^ 2,
   Ci ^ 2,
   Csig ^ 3,
   (Ci * Csig) ^ 3,
   (bracket Ri Ci),
   (bracket Rsig Csig),
   Ci * Rsig * Ci⁻¹ * (Ri * Rsig ^ 4 * Ri)⁻¹,
   Csig * Ri * Csig⁻¹ * (Rsig * Ri * Rsig⁻¹)⁻¹,
   (bracket T1 Tvi),
   (bracket T1 Tvj),
   (bracket T1 Tvk),
   (bracket Ti Tvi),
   (bracket Ti Tvj),
   (bracket Ti Tvk),
   (bracket Tj Tvi),
   (bracket Tj Tvj),
   (bracket Tj Tvk),
   (bracket Tk Tvi),
   (bracket Tk Tvj),
   (bracket Tk Tvk),
   (bracket Tsig Tvi),
   (bracket Tsig Tvj),
   (bracket Tsig Tvk),
   (bracket Tvi Tvj),
   (bracket Tvi Tvk),
   (bracket Tvj Tvk),
   (bracket T1 Ti) * (Tvi⁻¹ ^ 2)⁻¹,
   (bracket T1 Tj) * (Tvj⁻¹ ^ 2)⁻¹,
   (bracket T1 Tk) * (Tvk⁻¹ ^ 2)⁻¹,
   (bracket T1 Tsig) * (Tvi⁻¹ * Tvj⁻¹ * Tvk⁻¹)⁻¹,
   (bracket Ti Tj) * (Tvk ^ 2)⁻¹,
   (bracket Ti Tk) * (Tvj⁻¹ ^ 2)⁻¹,
   (bracket Tj Tk) * (Tvi ^ 2)⁻¹,
   (bracket Ti Tsig) * (Tvi * Tvj⁻¹ * Tvk)⁻¹,
   (bracket Tj Tsig) * (Tvi * Tvj * Tvk⁻¹)⁻¹,
   (bracket Tk Tsig) * (Tvi⁻¹ * Tvj * Tvk)⁻¹,
   T1 * Ti * Tj * Tk * (Tsig ^ 2 * Tvi * Tvj⁻¹ * Tvk)⁻¹,
   Ri * Ti * Ri⁻¹ * (T1⁻¹ * Tvi * Tvj * Tvk)⁻¹,
   Ri * Tj * Ri⁻¹ * Tk⁻¹,
   Ri * Tk * Ri⁻¹ * (Tj⁻¹ * Tvi * Tvj * Tvk)⁻¹,
   Ri * Tsig * Ri⁻¹ * (Tsig⁻¹ * Ti * Tk * Tvj * Tvk⁻¹)⁻¹,
   Ri * Tvi * Ri⁻¹ * Tvi⁻¹,
   Ri * Tvj * Ri⁻¹ * Tvj⁻¹,
   Ri * Tvk * Ri⁻¹ * Tvk⁻¹,
   Rsig * Ti * Rsig⁻¹ * (T1⁻¹ * Tk⁻¹ * Tsig * Tvj * Tvk ^ 2)⁻¹,
   Rsig * Tj * Rsig⁻¹ * (T1⁻¹ * Ti⁻¹ * Tsig * Tvi ^ 2 * Tvk)⁻¹,
   Rsig * Tk * Rsig⁻¹ * (T1⁻¹ * Tj⁻¹ * Tsig * Tvi * Tvj ^ 2)⁻¹,
   Rsig * Tsig * Rsig⁻¹ * (T1⁻¹ * Tsig)⁻¹,
   Rsig * Tvi * Rsig⁻¹ * Tvi⁻¹,
   Rsig * Tvj * Rsig⁻¹ * Tvj⁻¹,
   Rsig * Tvk * Rsig⁻¹ * Tvk⁻¹,
   Ci * T1 * Ci⁻¹ * (T1 * Tvj⁻¹ * Tvk⁻¹)⁻¹,
   Ci * Ti * Ci⁻¹ * (Ti * Tvj⁻¹ * Tvk⁻¹)⁻¹,
   Ci * Tj * Ci⁻¹ * (Tj⁻¹ * Tvi)⁻¹,
   Ci * Tk * Ci⁻¹ * (Tk⁻¹ * Tvi)⁻¹,
   Ci * Tsig * Ci⁻¹ * (Tj⁻¹ * Tk⁻¹ * Tsig * Tvj)⁻¹,
   Ci * Tvi * Ci⁻¹ * Tvi⁻¹,
   Ci * Tvj * Ci⁻¹ * (Tvj⁻¹)⁻¹,
   Ci * Tvk * Ci⁻¹ * (Tvk⁻¹)⁻¹,
   Csig * T1 * Csig⁻¹ * T1⁻¹,
   Csig * Ti * Csig⁻¹ * Tj⁻¹,
   Csig * Tj * Csig⁻¹ * Tk⁻¹,
   Csig * Tk * Csig⁻¹ * Ti⁻¹,
   Csig * Tsig * Csig⁻¹ * Tsig⁻¹,
   Csig * Tvk * Csig⁻¹ * Tvi⁻¹]

def relations (A B : X) : List X :=
  let I0 := A ^ 3
  let d := A ^ 4
  let c := B⁻¹ ^ 3
  let Csig := c
  let Ri := d⁻¹ * c⁻¹ * d * c⁻¹ * d * c⁻¹ * d⁻¹
  let Rsig := d⁻¹ * c * d * c * d⁻¹
  let Ci := d * c⁻¹ * d⁻¹ * c
  let T1 := I0 * B * Rsig⁻¹ ^ 2
  let Rj := c * Ri * c⁻¹
  let Rk := c * Rj * c⁻¹
  let Ti := Ri * T1 * Ri⁻¹
  let Tj := Rj * T1 * Rj⁻¹
  let Tk := Rk * T1 * Rk⁻¹
  let Tsig := Rsig * T1 * Rsig⁻¹
  let Tvi := Ri ^ 2 * T1 * Ri⁻¹ ^ 2 * T1 * (Ci * T1 * Ci⁻¹ * T1⁻¹)
  let Tvj := c * Tvi * c⁻¹
  let Tvk := c * Tvj * c⁻¹
  A ^ 6 :: Csig⁻¹ * Ci * Rsig⁻¹ * d⁻¹ ::
    cusp Ri Rsig Ci Csig T1 Ti Tj Tk Tsig Tvi Tvj Tvk

end

theorem length (a b : G) : (relations a b).length = 70 := rfl

set_option maxHeartbeats 1000000 in
theorem map_relations (f : G →* D) (a b : G) :
    (relations a b).map f = relations (f a) (f b) := by
  have h (i j l s x y z w u p q r : G) :
      (cusp i j l s x y z w u p q r).map f =
        cusp (f i) (f j) (f l) (f s) (f x) (f y) (f z) (f w) (f u) (f p) (f q) (f r) := by
    simp only [cusp,List.map_cons,List.map_nil,bracket,map_mul,map_inv,map_pow]
  simp only [relations,List.map_cons,h,map_mul,map_inv,map_pow]

abbrev Gen := Bool
def words : List (FreeGroup Gen) := relations (FreeGroup.of false) (FreeGroup.of true)
def rels : Set (FreeGroup Gen) := {r | r ∈ words}
abbrev H := PresentedGroup rels
def A : H := PresentedGroup.of false
def B : H := PresentedGroup.of true

theorem satisfies (a b : G) (f : FreeGroup Gen →* G)
    (ha : f (FreeGroup.of false) = a) (hb : f (FreeGroup.of true) = b) :
    (∀ r ∈ rels, f r = 1) ↔ ∀ x ∈ relations a b, x = 1 := by
  have h : words.map f = relations a b := by rw [words,map_relations,ha,hb]
  rw [← h]
  constructor
  · intro e x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    exact e r hr
  exact fun e r hr => e _ (List.mem_map.mpr ⟨r,hr,rfl⟩)

theorem holds (x : H) (hx : x ∈ relations A B) : x = 1 :=
  (satisfies A B (PresentedGroup.mk rels) rfl rfl).mp
    (fun _ hr => PresentedGroup.one_of_mem hr) x hx

theorem cubic_inv {x : G} (h : x ^ 3 = 1) : x ^ 2 = x⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rwa [← pow_succ]

theorem invol_inv {x : G} (h : x ^ 2 = 1) : x⁻¹ = x :=
  (eq_inv_of_mul_eq_one_left (by simpa only [sq] using h)).symm

theorem triangle {a b : G} (ha : a ^ 3 = 1) (hb : b ^ 3 = 1)
    (ht : (b * a⁻¹) ^ 2 = 1) :
    let t := b * a⁻¹
    let u := a⁻¹ * t * a
    u ^ 2 = 1 ∧ a⁻¹ * u * a = t * u ∧ t * u = u * t := by
  intro t u
  have hu : u ^ 2 = 1 := by
    have ht' : t*t = 1 := by rw [← sq]; exact ht
    unfold u
    rw [sq,mul_assoc,← mul_assoc a,← mul_assoc a,mul_inv_cancel,one_mul,
      ← mul_assoc, mul_assoc a⁻¹,ht',mul_one,inv_mul_cancel]
  have eq : a⁻¹ * u * a = t * u := by
    have inv : a⁻¹ ^ 2 = a := by rw [inv_pow,cubic_inv ha,inv_inv]
    calc
      _ = a⁻¹ ^ 2 * t * a ^ 2 := by unfold u; simp only [sq,mul_assoc]
      _ = a * t * a⁻¹ := by rw [inv,cubic_inv ha]
      _ = t⁻¹ * u⁻¹ := by
        have invb : b⁻¹ ^ 2 = b := by rw [inv_pow,cubic_inv hb,inv_inv]
        have u' : u = a⁻¹ * b := by unfold u t; simp [mul_assoc]
        rw [u']
        unfold t
        simp only [mul_inv_rev,inv_inv,mul_assoc]
        rw [← sq,inv,← mul_assoc b⁻¹,← sq,invb]
      _ = t * u := by rw [invol_inv ht,invol_inv hu]
  have e : (t*u)⁻¹ = t*u := by
    rw [← eq,mul_inv_rev,mul_inv_rev,inv_inv,invol_inv hu,← mul_assoc a⁻¹ u a]
  rw [mul_inv_rev t u,invol_inv hu,show t⁻¹ = t from invol_inv ht] at e
  exact ⟨hu,eq,e.symm⟩

theorem reduced {a b : G} (ha : a ^ 3 = 1) (hb : b ^ 3 = 1)
    (ht : (b * a⁻¹) ^ 2 = 1) :
    let t := b * a⁻¹
    let u := a⁻¹ * t * a
    relations a b = 1 :: 1 :: cusp 1 a⁻¹ 1 1 t t t t u 1 1 1 := by
  have four : a ^ 4 = a := by rw [pow_succ,ha,one_mul]
  have six : a ^ 6 = 1 := by rw [show 6 = 3*2 by decide,pow_mul,ha,one_pow]
  have sqt : b * a⁻¹ * (b * a⁻¹) = 1 := by rw [← sq,ht]
  simp only [relations,six,ha,four,inv_pow,hb,inv_one,one_mul,mul_one,inv_mul_cancel,
    mul_inv_cancel,inv_inv,one_pow,cubic_inv ha,sqt]

set_option maxHeartbeats 900000 in
theorem triangle_relations {a b : G} (ha : a ^ 3 = 1) (hb : b ^ 3 = 1)
    (ht : (b * a⁻¹) ^ 2 = 1) : ∀ x ∈ relations a b, x = 1 := by
  rw [reduced ha hb ht]
  let t := b * a⁻¹
  let u := a⁻¹ * t * a
  have hh : u ^ 2 = 1 ∧ a⁻¹ * u * a = t * u ∧ t * u = u * t := triangle ha hb ht
  have it : t⁻¹ = t := invol_inv ht
  have iu := invol_inv hh.1
  have tt : t * t = 1 := by rw [← sq]; exact ht
  have uu : u * u = 1 := by rw [← sq,hh.1]
  have four : a⁻¹ ^ 4 = a⁻¹ := by rw [pow_succ,inv_pow,ha,inv_one,one_mul]
  have pair : t * u * t = u := by rw [hh.2.2,mul_assoc,tt,mul_one]
  have pair' : u * t * t = u := by rw [mul_assoc,tt,mul_one]
  have au : a⁻¹ * t * a = u := rfl
  have ai : a⁻¹ * a⁻¹ = a := by rw [← sq,inv_pow,cubic_inv ha,inv_inv]
  change ∀ x ∈ (1 :: 1 :: cusp 1 a⁻¹ 1 1 t t t t u 1 1 1), x = 1
  simp only [cusp,bracket,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    one_pow,inv_one,one_mul,mul_one,inv_inv,inv_mul_cancel,mul_inv_cancel,ha,
    show a⁻¹ ^ 3 = 1 by rw [inv_pow,ha,inv_one],four,ai,cubic_inv ha,
    it,iu,tt,uu,hh.1,pair,pair',hh.2.1,au,and_self]

theorem abelian_values {M : Type} [CommGroup M] (f : H →* M) :
    f A = f B ∧ f B ^ 3 = 1 := by
  let a := f A
  let b := f B
  have h (x : M) (hx : x ∈ relations a b) : x = 1 := by
    unfold a b at hx
    rw [← map_relations] at hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    rw [holds w hw,map_one]
  have six : a ^ 6 = 1 := h _ (List.getElem_mem (show 0 < (relations a b).length by rw [length]; decide))
  have nine : (b⁻¹ ^ 3) ^ 3 = 1 :=
    h _ (List.getElem_mem (show 7 < (relations a b).length by rw [length]; decide))
  rw [← pow_mul,inv_pow,inv_eq_one] at nine
  change b ^ 9 = 1 at nine
  let r := (a ^ 4)⁻¹ * b⁻¹ ^ 3 * a ^ 4 * b⁻¹ ^ 3 * (a ^ 4)⁻¹
  let t := a ^ 3 * b * r⁻¹ ^ 2
  let u := r * t * r⁻¹
  have rel : r * u * r⁻¹ * (t⁻¹ * u)⁻¹ = 1 :=
    h _ (List.getElem_mem (show 52 < (relations a b).length by rw [length]; decide))
  have t1 : t = 1 := by
    rw [mul_right_comm r u, mul_inv_cancel,one_mul,mul_inv_rev,inv_inv,
      ← mul_assoc,mul_inv_cancel,one_mul] at rel
    exact rel
  have ri : r⁻¹ = a ^ 4 * b ^ 6 := by
    unfold r
    simp only [mul_inv_rev,inv_inv,← inv_pow]
    rw [inv_pow a,show b ^ 6 = b ^ 3 * b ^ 3 by rw [← pow_add]]
    calc
      _ = (a ^ 4 * b ^ 3 * b ^ 3) * ((a ^ 4)⁻¹ * a ^ 4) := by ac_rfl
      _ = _ := by rw [inv_mul_cancel,mul_one,mul_assoc]
  have hit : a ^ 11 * b ^ 13 = 1 := by
    rw [show 11 = 3 + 4 * 2 by decide,show 13 = 1 + 6 * 2 by decide,
      pow_add,pow_add,pow_one,pow_mul,pow_mul]
    unfold t at t1
    rw [ri,mul_pow] at t1
    rw [mul_mul_mul_comm]
    exact t1
  have eq : a = b ^ 4 := by
    have m : a ^ 11 * a = 1 := by
      rw [← pow_succ,show 11 + 1 = 6 * 2 by decide,pow_mul,six,one_pow]
    rw [show 13 = 9 + 4 by decide,pow_add,nine,one_mul] at hit
    exact mul_left_cancel (m.trans hit.symm)
  have cube : b ^ 3 = 1 := by
    rw [eq,← pow_mul] at six
    have e : b ^ 3 * b ^ (4 * 6) = 1 := by
      rw [← pow_add,show 3 + 4 * 6 = 9 * 3 by decide,pow_mul,nine,one_pow]
    rwa [six,mul_one] at e
  exact ⟨eq.trans (by rw [pow_succ,cube,one_mul]),cube⟩

abbrev C₃ := Multiplicative (ZMod 3)
def unit : C₃ := .ofAdd 1

theorem cube : unit ^ 3 = 1 := by decide

theorem send_relations :
    ∀ r ∈ rels, FreeGroup.lift (fun _ : Gen => unit) r = 1 :=
  (satisfies unit unit _ FreeGroup.lift_apply_of FreeGroup.lift_apply_of).mpr
    (triangle_relations cube cube (by rw [mul_inv_cancel,one_pow]))

def cubic : H →* C₃ := PresentedGroup.toGroup send_relations

theorem cubic_generator (i : Gen) : cubic (PresentedGroup.of i) = unit :=
  PresentedGroup.toGroup.of send_relations

def back : C₃ →* Abelianization H where
  toFun x := Abelianization.of B ^ x.toAdd.val
  map_one' := pow_zero _
  map_mul' x y := by
    let m := x.toAdd.val + y.toAdd.val
    change Abelianization.of B ^ (x.toAdd + y.toAdd).val = _
    rw [ZMod.val_add,← pow_add]
    have h := congrArg (fun n : ℕ => Abelianization.of B ^ n) (Nat.mod_add_div m 3)
    rw [pow_add,pow_mul,(abelian_values Abelianization.of).2,one_pow,mul_one] at h
    exact h

theorem back_unit : back unit = Abelianization.of B := pow_one _

def abelianization : Abelianization H ≃* C₃ :=
  MonoidHom.toMulEquiv (Abelianization.lift cubic) back (by
    apply Abelianization.hom_ext
    apply PresentedGroup.ext
    intro i
    change back (Abelianization.lift cubic (Abelianization.of (PresentedGroup.of i))) =
      Abelianization.of (PresentedGroup.of i)
    rw [Abelianization.lift_apply_of,cubic_generator,back_unit]
    cases i
    · exact (abelian_values Abelianization.of).1.symm
    rfl) (by
    apply MonoidHom.ext
    intro x
    change Abelianization.lift cubic (Abelianization.of B ^ x.toAdd.val) = x
    rw [map_pow,Abelianization.lift_apply_of,B,cubic_generator]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow,nsmul_eq_mul]
    change (x.toAdd.val : ZMod 3) * 1 = _
    rw [mul_one,ZMod.natCast_zmod_val])

end
end ACSP.Hurwitz.Words
