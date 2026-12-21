import ACSP.SwitchAxes

/-!
# The second operator at all auxiliary places

Choose one translating element with the required component at every
auxiliary place. The other components of this element commute with
the local group at the place being considered.
-/
namespace ACSP.Balls
open Sp.Line ClassSet Matrix
noncomputable section
variable {T k J : Type} [Field k] [Group T] [TopologicalSpace T]
    {Δ : Subgroup T} {θ : T ≃* T}
    (v : J → OddPlace T k Δ) (M : ∀ j, (v j).MatrixAt θ)
    (comm : ∀ i j, i ≠ j → ∀ g h, Commute ((v i).i g) ((v j).i h))
    (R : Subgroup T) (inside : ∀ j g, (v j).i g ∈ R)

include comm inside in
theorem switch_at (S : Finset J) :
    ∃ s ∈ R, (∀ j ∈ S, ∀ g, θ ((v j).i g)*s = s*(v j).i ((v j).exchange (M j).a g)) ∧
      ∀ j ∉ S, ∀ g, Commute ((v j).i g) s := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,R.one_mem,by simp,fun _ _ _ => Commute.one_right _⟩
  | @insert j S fresh ih =>
    obtain ⟨s,mem,old,away⟩ := ih
    obtain ⟨h,e⟩ := (M j).interchange
    refine ⟨s*(v j).i h,R.mul_mem mem (inside _ _),?_,?_⟩
    · intro l hl g
      rcases Finset.mem_insert.mp hl with rfl|prev
      · rw [← mul_assoc,(M _).comm,(away _ fresh _).eq,← (M _).comm,mul_assoc,e,← mul_assoc]
      · have ne : l ≠ j := by rintro rfl; exact fresh prev
        rw [← mul_assoc,old l prev,mul_assoc,(comm l j ne _ _).eq,← mul_assoc]
    · intro l hl g
      rw [Finset.mem_insert,not_or] at hl
      exact (away _ hl.2 _).mul_right (comm l j hl.1 g h)

variable {W Z : Submodule k (T → k)}

def OddPlace.Lower (u : OddPlace T k Δ) (m : ℕ) (a : u.F) (B : Z →ₗ[k] T → k) :=
  ∀ X g, u.Level m X g → post Z (u.i g) B = (u.ψ (a*u.red (X 1 0)) : k) • B

theorem OddPlace.power (u : OddPlace T k Δ) (Q : ℕ) (c : u.F) :
    (u.ψ c : k)^Q = u.ψ ((Q:u.F)*c) := by
  induction Q with
  | zero =>
    have z : u.ψ 0 = 1 := by
      apply mul_left_cancel (a := u.ψ 0)
      rw [← u.add,add_zero,mul_one]
    simp [z]
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,u.add,Units.val_mul]

include comm inside in
theorem second_operator [Finite J] (pres : ∀ s ∈ R, θ.symm s ∈ R)
    (Q : ℕ) (α : k ≃+* k) (coeff : ∀ x, α x = x^Q)
    (tw : ∀ z, z ∈ Z ↔ ∃ w ∈ W, z = fun t => w (θ t)^Q)
    (m : J → ℕ) (a : ∀ j, (v j).F) {A : W →ₗ[k] T → k}
    (op : A ∈ operators R W) (ne : A ≠ 0) (upper : ∀ j, (v j).Upper (m j) (a j) A) :
    ∃ B ∈ operators R Z, B ≠ 0 ∧ ∀ j,
      (v j).Lower (m j) (-((Q:(v j).F)*(v j).red (M j).a.val)*a j) B := by
  let _ := Fintype.ofFinite J
  obtain ⟨s,mem,eq,_⟩ := switch_at v M comm R inside Finset.univ
  have ht : ∀ z, z ∈ Z ↔ ∃ w ∈ W, z = fun t => α (w (θ t)) := by simp_rw [coeff]; exact tw
  obtain ⟨B,hb,nb,act⟩ := twisted_operator op ne θ pres α ht mem
  refine ⟨B,hb,nb,?_⟩
  intro j X g level
  have e := act _ _ (eq j (Finset.mem_univ _) g) _ (upper j _ _
    ((v j).level_exchange (M j).a level))
  rw [coeff,OddPlace.power] at e
  have val : (v j).switched (M j).a X 0 1 = -((M j).a.val*X 1 0) := rfl
  rw [val,map_neg,map_mul] at e
  rw [e]
  congr 3
  ring

end
end ACSP.Balls
