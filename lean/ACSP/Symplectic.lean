import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Symplectic shears and transvections

Work with Mathlib's symplectic matrix group over an arbitrary field.
Every transvection is an upper or lower shear, or a conjugate of one
by a lower shear. The key fact is that a symmetric matrix can send a
given nonzero column to any column.
-/
namespace ACSP.Sp
open Matrix
open scoped Matrix

abbrev Vec (I P : Type*) := I ⊕ I → P
abbrev GroupSp (I P : Type*) [Fintype I] [DecidableEq I] [Field P] :=
  ↥(symplecticGroup I P)

variable {I P : Type*} [Fintype I] [DecidableEq I] [Field P]

def act (g : GroupSp I P) (x : Vec I P) := g.val *ᵥ x

theorem act_mul (g h : GroupSp I P) (x : Vec I P) :
    act (g*h) x = act g (act h x) := (mulVec_mulVec _ _ _).symm

@[simp] theorem act_one (x : Vec I P) : act 1 x = x := one_mulVec x

def form (x y : Vec I P) : P := x ⬝ᵥ J I P *ᵥ y

theorem form_pair (x y u v : I → P) :
    form (Sum.elim x y) (Sum.elim u v) = -(x ⬝ᵥ v) + y ⬝ᵥ u := by
  simp [form,J,fromBlocks_mulVec,dotProduct,Fintype.sum_sum_type,neg_mulVec,Finset.sum_neg_distrib]

theorem alt (x : Vec I P) : form x x = 0 := by
  have e : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext (i|i) <;> rfl
  rw [e,form_pair,dotProduct_comm,neg_add_cancel]

theorem skew (x y : Vec I P) : form x y = -form y x := by
  have h := alt (x+y)
  unfold form at h ⊢
  rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,
    show x ⬝ᵥ J I P *ᵥ x = 0 from alt x,
    show y ⬝ᵥ J I P *ᵥ y = 0 from alt y,zero_add,add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem preserved (g : GroupSp I P) (x y : Vec I P) :
    form (act g x) (act g y) = form x y := by
  unfold act form
  rw [← vecMul_transpose,dotProduct_mulVec (x ᵥ* g.valᵀ),← dotProduct_mulVec,
    ← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,
    SymplecticGroup.mem_iff'.mp g.property]

def basis (P : Type*) [Field P] (i : I ⊕ I) : Vec I P := Pi.single i 1

theorem partner (i : I ⊕ I) (x : Vec I P) :
    form (J I P *ᵥ basis P i) x = x i := by
  unfold form basis
  rw [← vecMul_transpose,← dotProduct_mulVec,mulVec_mulVec,J_transpose,Matrix.neg_mul,
    J_squared,neg_neg,one_mulVec,single_dotProduct,one_mul]

def upper (B : Matrix I I P) (sym : B.IsSymm) : GroupSp I P :=
  ⟨fromBlocks 1 B 0 1,SymplecticGroup.fromBlocks_mem_iff.mpr (by simp [sym.eq])⟩

def lower (B : Matrix I I P) (sym : B.IsSymm) : GroupSp I P :=
  ⟨fromBlocks 1 0 B 1,SymplecticGroup.fromBlocks_mem_iff.mpr (by simp [sym.eq])⟩

theorem upper_act (B : Matrix I I P) (sym : B.IsSymm) (x y : I → P) :
    act (upper B sym) (Sum.elim x y) = Sum.elim (x + B *ᵥ y) y := by
  simp [act,upper,fromBlocks_mulVec]

theorem lower_act (B : Matrix I I P) (sym : B.IsSymm) (x y : I → P) :
    act (lower B sym) (Sum.elim x y) = Sum.elim x (B *ᵥ x + y) := by
  simp [act,lower,fromBlocks_mulVec]

omit [DecidableEq I] in
theorem outer (u v x : I → P) : vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  rw [vecMulVec_mulVec]
  ext i
  exact mul_comm _ _

theorem symmetric_move (x y : I → P) (nx : x ≠ 0) :
    ∃ B : Matrix I I P, B.IsSymm ∧ B *ᵥ x = y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nx
  let z : I → P := Pi.single i ((x i)⁻¹)
  have e : z ⬝ᵥ x = 1 := by rw [show z = Pi.single i ((x i)⁻¹) from rfl,
    single_dotProduct,inv_mul_cancel₀ hi]
  refine ⟨vecMulVec y z + vecMulVec z y - (y ⬝ᵥ x) • vecMulVec z z,?_,?_⟩
  · simp only [Matrix.IsSymm,transpose_sub,transpose_add,transpose_smul,transpose_vecMulVec]
    rw [add_comm]
  · rw [sub_mulVec,add_mulVec,smul_mulVec,outer,outer,outer,e,one_smul,one_smul,
      add_sub_cancel_right]

def HasTransvection (H : Subgroup (GroupSp I P)) (v : Vec I P) (a : P) : Prop :=
  ∃ g ∈ H, ∀ x, act g x = x + (a * form v x) • v

theorem conjugate {H : Subgroup (GroupSp I P)} {v : Vec I P} {a : P}
    (tr : HasTransvection H v a) (u : GroupSp I P) (hu : u ∈ H) :
    HasTransvection H (act u v) a := by
  obtain ⟨g,hg,eq⟩ := tr
  refine ⟨u*g*u⁻¹,H.mul_mem (H.mul_mem hu hg) (H.inv_mem hu),fun x => ?_⟩
  have back : act u (act u⁻¹ x) = x := by rw [← act_mul,mul_inv_cancel,act_one]
  have pair : form (act u v) x = form v (act u⁻¹ x) := by
    rw [← preserved u v (act u⁻¹ x),back]
  rw [act_mul,act_mul,eq,pair]
  unfold act at back ⊢
  rw [mulVec_add,mulVec_smul,back]

theorem split {I P : Type*} (v : Vec I P) : ∃ x y : I → P, v = Sum.elim x y :=
  ⟨v ∘ Sum.inl,v ∘ Sum.inr,by ext (i|i) <;> rfl⟩

theorem all_transvections {H : Subgroup (GroupSp I P)}
    (up : ∀ B : Matrix I I P, ∀ h : B.IsSymm, upper B h ∈ H)
    (lo : ∀ B : Matrix I I P, ∀ h : B.IsSymm, lower B h ∈ H)
    (v : Vec I P) (a : P) : HasTransvection H v a := by
  obtain ⟨x,y,rfl⟩ := split v
  by_cases nx : x = 0
  · subst x
    let B := a • vecMulVec y y
    have sym : B.IsSymm := (show (vecMulVec y y).IsSymm from transpose_vecMulVec y y).smul a
    refine ⟨lower B sym,lo B sym,fun u => ?_⟩
    obtain ⟨z,w,rfl⟩ := split u
    rw [lower_act,form_pair,zero_dotProduct,neg_zero,zero_add]
    unfold B
    rw [smul_mulVec,outer,← mul_smul]
    ext (i|i) <;> simp [add_comm]
  obtain ⟨B,sym,bx⟩ := symmetric_move x y nx
  have tr : HasTransvection H (Sum.elim x 0) a := by
    let A := (-a) • vecMulVec x x
    have sa : A.IsSymm := (show (vecMulVec x x).IsSymm from transpose_vecMulVec x x).smul (-a)
    refine ⟨upper A sa,up A sa,fun u => ?_⟩
    obtain ⟨z,w,rfl⟩ := split u
    rw [upper_act,form_pair,zero_dotProduct,add_zero]
    unfold A
    rw [smul_mulVec,outer,← mul_smul,neg_mul,mul_neg]
    ext (i|i) <;> simp
  have moved := conjugate tr (lower B sym) (lo B sym)
  rwa [lower_act,bx,add_zero] at moved

end ACSP.Sp
