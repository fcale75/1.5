import ACSP.Transvections

/-!
# When two transverse families commute in a quotient

Commutativity identifies the images with parameters a and 4a.
The difference 3a ranges over the field in characteristic zero.
Transitivity on nonzero vectors and generation finish the argument.
-/
namespace ACSP.Sp
open Matrix
open scoped Matrix

variable {P I G : Type*} [Field P] [Fintype I] [DecidableEq I] [Group G]
    (φ : GroupSp I P →* G) {x z : Vec I P}

theorem trv_commute (x : Vec I P) (a b : P) : Commute (trv x a) (trv x b) :=
  trv_orthogonal (alt _) a b

theorem kill_line [CharZero P] (nz : form z x ≠ 0)
    (cm : ∀ a b, Commute (φ (trv z a)) (φ (trv x b))) (b : P) : φ (trv x b) = 1 := by
  obtain ⟨u,v,w,e⟩ := trv_double nz
  let a := b / 3
  have h : Commute (φ (trv z u * trv x v * trv z w)) (φ (trv x a)) := by
    rw [map_mul,map_mul]
    exact ((cm u a).mul_left ((trv_commute _ _ _).map φ)).mul_left (cm w a)
  have eq := trv_same φ _ _ h
  rw [e,trv_scale,show (2:P)^2 * a = b+a by unfold a; ring,trv_add,map_mul] at eq
  exact mul_right_cancel (eq.trans (one_mul _).symm)

theorem move_between {y : Vec I P} (nx : x ≠ 0) (ny : y ≠ 0) :
    ∃ u : GroupSp I P, act u x = y := by
  obtain ⟨i,ne⟩ := Function.ne_iff.mp nx
  let v : I → P := Pi.single (Sum.elim id id i) 1
  have nv : v ≠ 0 := fun e => by simpa [v] using congrFun e (Sum.elim id id i)
  obtain ⟨g,hg⟩ := move_column nv x nx
  obtain ⟨h,hh⟩ := move_column nv y ny
  exact ⟨h*g⁻¹,by rw [← hg,← act_mul,inv_mul_cancel_right,hh]⟩

theorem kernel_full (nx : x ≠ 0) (kill : ∀ b, φ (trv x b) = 1) : φ.ker = ⊤ := by
  apply generate
  intro y b
  by_cases zy : y = 0
  · exact ⟨1,φ.ker.one_mem,fun v => by simp [zy]⟩
  obtain ⟨u,rfl⟩ := move_between nx zy
  exact ⟨trv _ b,by rw [MonoidHom.mem_ker,trv_conjugate,map_mul,map_mul,kill,
    mul_one,map_inv,mul_inv_cancel],trv_act _ _⟩

theorem full_of_moving [CharZero P] {g : GroupSp I P} (kg : φ g = 1)
    (orth : form z x = 0) (moves : form z (act g x) ≠ 0) : φ.ker = ⊤ := by
  have ne : act g x ≠ 0 := by
    intro e
    apply moves
    simp [e,form]
  apply kernel_full φ ne
  apply kill_line φ moves
  intro a b
  rw [trv_conjugate,map_mul,map_mul,map_inv,kg,inv_one,one_mul,mul_one]
  exact (trv_orthogonal orth a b).map φ

end ACSP.Sp
