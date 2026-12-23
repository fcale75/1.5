import ACSP.HurwitzMatrixLaws

/-!
# Reading translation coordinates modulo sign

Opposite signs cannot identify a nontrivial translation with a
diagonal matrix. This only uses the two entries in its last column.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

def Diag (g : Projective) : Prop :=
  ∃ y : Linear, project y = g ∧ ∃ l m, mat y = D l m

def Trans (g : Projective) (b a : Q) : Prop :=
  ∃ y : Linear, project y = g ∧ mat y = T b a

def Horiz (g : Projective) (b : Q) := ∃ a, Trans g b a

theorem Diag.mul {x y : Projective} (a : Diag x) (b : Diag y) : Diag (x*y) := by
  obtain ⟨u,rfl,l,m,e⟩ := a
  obtain ⟨v,rfl,s,t,f⟩ := b
  exact ⟨u*v,map_mul _ _ _,_,_,by rw [mat_mul,e,f,D_mul]⟩

theorem Diag.inv {x : Projective} (a : Diag x) : Diag x⁻¹ := by
  obtain ⟨u,rfl,l,m,e⟩ := a
  exact ⟨u⁻¹,map_inv _ _,_,_,by rw [mat_inv,e,D_adj]⟩

theorem Trans.mul {x y : Projective} {a b c d : Q}
    (s : Trans x b a) (t : Trans y d c) : Trans (x*y) (b+d) (a+c-star b*d) := by
  obtain ⟨u,rfl,e⟩ := s
  obtain ⟨v,rfl,f⟩ := t
  exact ⟨u*v,map_mul _ _ _,by rw [mat_mul,e,f,T_mul]⟩

theorem Trans.inv {x : Projective} {a b : Q} (s : Trans x b a) :
    Trans x⁻¹ (-b) (star a) := by
  obtain ⟨u,rfl,e⟩ := s
  exact ⟨u⁻¹,map_inv _ _,by rw [mat_inv,e,T_adj]⟩

theorem Trans.zero {x y : Projective} {a b : Q}
    (s : Trans x b a) (t : Diag y) (e : x*y = 1) : b = 0 ∧ a = 0 := by
  obtain ⟨u,rfl,hu⟩ := s
  obtain ⟨v,hv,l,m,f⟩ := t.inv
  rw [mul_eq_one_iff_eq_inv,← hv] at e
  rcases (project_eq v u).mp e.symm with h | h
  · exact T_eq_D (hu.symm.trans (h.trans f))
  · have eq : T b a = -(D l m) := by rw [← hu,h,f]
    have b0 := congrArg (fun A : M => A 1 2) eq
    have a0 := congrArg (fun A : M => A 0 2) eq
    change b = -(0 : Q) at b0
    change a = -(0 : Q) at a0
    exact ⟨b0.trans neg_zero,a0.trans neg_zero⟩

theorem unit_trans : Trans 1 0 0 := ⟨1,map_one _,T_one.symm⟩

theorem Horiz.mul {x y : Projective} {b d : Q} (s : Horiz x b) (t : Horiz y d) :
    Horiz (x*y) (b+d) := by
  obtain ⟨_,a⟩ := s
  obtain ⟨_,c⟩ := t
  exact ⟨_,a.mul c⟩

theorem Horiz.zpow {x : Projective} {b : Q} (s : Horiz x b) (n : ℤ) :
    Horiz (x ^ n) (n • b) := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero,zero_smul]; exact ⟨_,unit_trans⟩
  | succ n ih => rw [zpow_add_one,add_zsmul,one_zsmul]; exact ih.mul s
  | pred n ih =>
    obtain ⟨_,a⟩ := s
    rw [zpow_sub_one,sub_zsmul,one_zsmul]
    exact ih.mul ⟨_,a.inv⟩

theorem Trans.central_mul {x y : Projective} {a c : Q}
    (s : Trans x 0 a) (t : Trans y 0 c) : Trans (x*y) 0 (a+c) := by
  simpa using s.mul t

theorem Trans.central_zpow {x : Projective} {a : Q} (s : Trans x 0 a) (ha : star a = -a)
    (n : ℤ) : Trans (x ^ n) 0 (n • a) := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero,zero_smul]; exact unit_trans
  | succ n ih => rw [zpow_add_one,add_zsmul,one_zsmul]; exact ih.central_mul s
  | pred n ih =>
    rw [zpow_sub_one,sub_zsmul,one_zsmul]
    exact ih.central_mul (by simpa only [neg_zero,ha] using s.inv)

end
end ACSP.Hurwitz.Arithmetic
