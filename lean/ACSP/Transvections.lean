import ACSP.DiagonalTorus

/-!
# Transvections and their conjugates

Use T(x,a)y = y + a⟨x,y⟩x. In a quotient where two transverse
families commute, a product of three such transvections doubles x
without changing the image of its family under conjugation.
-/
namespace ACSP.Sp
open Matrix
open scoped Matrix
noncomputable section

variable {P I : Type*} [Field P] [Fintype I] [DecidableEq I]

theorem eq_of_act {g h : GroupSp I P} (eq : ∀ x, act g x = act h x) : g = h := by
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  exact eq _

theorem transvection_exists (x : Vec I P) (a : P) :
    ∃ u : GroupSp I P, ∀ y, act u y = y + (a * form x y) • x := by
  obtain ⟨u,_,e⟩ := all_transvections (H := ⊤) (fun _ _ => trivial) (fun _ _ => trivial) x a
  exact ⟨u,e⟩

def trv (x : Vec I P) (a : P) := (transvection_exists x a).choose

theorem trv_act (x : Vec I P) (a : P) (y : Vec I P) :
    act (trv x a) y = y + (a * form x y) • x := (transvection_exists x a).choose_spec _

theorem trv_conjugate (g : GroupSp I P) (x : Vec I P) (a : P) :
    trv (act g x) a = g * trv x a * g⁻¹ := by
  apply eq_of_act
  intro y
  have back : act g (act g⁻¹ y) = y := by rw [← act_mul,mul_inv_cancel,act_one]
  have eq := preserved g x (act g⁻¹ y)
  rw [back] at eq
  rw [act_mul,act_mul,trv_act,trv_act,eq]
  unfold act at back ⊢
  rw [mulVec_add,mulVec_smul,back]

theorem form_sum (x y z : Vec I P) (a : P) :
    form x (y + a • z) = form x y + a * form x z := by
  unfold form
  rw [mulVec_add,mulVec_smul,dotProduct_add,dotProduct_smul,smul_eq_mul]

theorem trv_add (x : Vec I P) (a b : P) : trv x (a+b) = trv x a * trv x b := by
  apply eq_of_act
  intro y
  rw [act_mul,trv_act,trv_act,trv_act,form_sum,alt,mul_zero,add_zero,add_mul,add_smul]
  abel

theorem trv_scale (x : Vec I P) (a c : P) : trv (c • x) a = trv x (c^2*a) := by
  apply eq_of_act
  intro y
  rw [trv_act,trv_act,show form (c • x) y = c * form x y by
    unfold form; rw [smul_dotProduct,smul_eq_mul],smul_smul]
  congr 2
  ring

theorem trv_orthogonal {x y : Vec I P} (orth : form x y = 0) (a b : P) :
    Commute (trv x a) (trv y b) := by
  have h := trv_conjugate (trv x a) y b
  rw [trv_act,orth,mul_zero,zero_smul,add_zero] at h
  exact (mul_inv_eq_iff_eq_mul.mp h.symm)

variable {G : Type*} [Group G] (φ : GroupSp I P →* G) {x z : Vec I P}

theorem trv_same (a : P) (g : GroupSp I P) (comm : Commute (φ g) (φ (trv x a))) :
    φ (trv (act g x) a) = φ (trv x a) := by
  rw [trv_conjugate,map_mul,map_mul,map_inv,comm.mul_inv_cancel]

theorem trv_double [CharZero P] (nz : form z x ≠ 0) :
    ∃ a b c : P, act (trv z a * trv x b * trv z c) x = (2:P) • x := by
  let p := form z x
  refine ⟨-(2*p)⁻¹,-p⁻¹,p⁻¹,?_⟩
  have one : p⁻¹ * form z x = 1 := inv_mul_cancel₀ nz
  have mid : -p⁻¹ * form x (x + z) = 1 := by
    rw [show form x (x+z) = form x x + form x z by
      unfold form; rw [mulVec_add,dotProduct_add],alt,zero_add,skew x z,neg_mul_neg,one]
  have last : -(2*p)⁻¹ * form z (x + z + x) = -1 := by
    have e : form z (x + z + x) = 2*p := by
      rw [show form z (x+z+x) = form z x + form z z + form z x by
        unfold form; rw [mulVec_add,mulVec_add,dotProduct_add,dotProduct_add],alt,add_zero,two_mul]
    rw [e,neg_mul,inv_mul_cancel₀ (mul_ne_zero two_ne_zero nz)]
  rw [act_mul,act_mul,trv_act,trv_act,trv_act,one,one_smul,mid,one_smul,last,neg_smul,
    one_smul,two_smul]
  abel

end
end ACSP.Sp
