import ACSP.Symplectic

/-!
# Opposite symmetric shears generate the symplectic group

Correct one basis vector at a time by transvections fixing all previously
corrected ones. If the vector and its desired image are orthogonal, use
the dual basis vector, its transform, or their sum for an intermediate
step. No restriction on the size or characteristic of the field is needed.
-/
namespace ACSP.Sp
open Matrix

variable {I P : Type*} [Fintype I] [DecidableEq I] [Field P]
    {H : Subgroup (GroupSp I P)}

theorem step (all : ∀ v a, HasTransvection H v a) (S : Finset (I ⊕ I))
    (v y : Vec I P) (orth : ∀ j ∈ S, form v (basis P j) = 0)
    (ne : form v y ≠ 0) :
    ∃ h ∈ H, (∀ j ∈ S, act h (basis P j) = basis P j) ∧ act h y = y + v := by
  obtain ⟨h,mem,eq⟩ := all v (form v y)⁻¹
  exact ⟨h,mem,fun j hj => by rw [eq,orth j hj,mul_zero,zero_smul,add_zero],
    by rw [eq,inv_mul_cancel₀ ne,one_smul]⟩

theorem correct (all : ∀ v a, HasTransvection H v a) (S : Finset (I ⊕ I))
    (i : I ⊕ I) (g : GroupSp I P) (fixed : ∀ j ∈ S, act g (basis P j) = basis P j)
    (ne : form (basis P i) (act g (basis P i)) ≠ 0) :
    ∃ h ∈ H, (∀ j ∈ S, act h (basis P j) = basis P j) ∧
      act (h*g) (basis P i) = basis P i := by
  let x := basis P i
  let y := act g x
  have orth (j) (hj : j ∈ S) : form (x-y) (basis P j) = 0 := by
    have e := preserved g x (basis P j)
    rw [fixed j hj] at e
    unfold form y
    rw [sub_dotProduct,sub_eq_zero]
    exact e.symm
  have h : form (x-y) y ≠ 0 := by
    have e : form (x-y) y = form x y - form y y := sub_dotProduct _ _ _
    rw [e,alt,sub_zero]
    exact ne
  obtain ⟨h,mem,fix,move⟩ := step all S (x-y) y orth h
  refine ⟨h,mem,fix,?_⟩
  rw [act_mul]
  exact move.trans (add_sub_cancel _ _)

theorem intermediate (S : Finset (I ⊕ I)) (i : I ⊕ I) (notin : i ∉ S)
    (g : GroupSp I P) (fixed : ∀ j ∈ S, act g (basis P j) = basis P j) :
    ∃ d : Vec I P, (∀ j ∈ S, form d (basis P j) = 0) ∧
      form d (basis P i) ≠ 0 ∧ form d (act g (basis P i)) ≠ 0 := by
  let u := J I P *ᵥ basis P i
  let v := act g u
  have one : form u (basis P i) = 1 := by unfold u; rw [partner]; simp [basis]
  have two : form v (act g (basis P i)) = 1 := (preserved g u _).trans one
  have left (j) (hj : j ∈ S) : form u (basis P j) = 0 := by
    have ne : i ≠ j := fun e => notin (e.symm ▸ hj)
    unfold u
    rw [partner]
    simp [basis,ne]
  have right (j) (hj : j ∈ S) : form v (basis P j) = 0 := by
    have e := preserved g u (basis P j)
    rw [fixed j hj,left j hj] at e
    exact e
  by_cases a : form u (act g (basis P i)) = 0
  · by_cases b : form v (basis P i) = 0
    · have sum (x : Vec I P) : form (u+v) x = form u x + form v x := add_dotProduct _ _ _
      exact ⟨u+v,fun j hj => by rw [sum,left j hj,right j hj,add_zero],
        by rw [sum,one,b,add_zero]; exact one_ne_zero,
        by rw [sum,a,two,zero_add]; exact one_ne_zero⟩
    exact ⟨v,right,b,by rw [two]; exact one_ne_zero⟩
  exact ⟨u,left,by rw [one]; exact one_ne_zero,a⟩

theorem generate (all : ∀ v a, HasTransvection H v a) : H = ⊤ := by
  apply top_unique
  intro g _
  have build (S : Finset (I ⊕ I)) :
      ∃ u ∈ H, ∀ i ∈ S, act (u*g) (basis P i) = basis P i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,H.one_mem,by simp⟩
    | @insert i S out ih =>
      obtain ⟨u,hu,fix⟩ := ih
      have prep : ∃ v ∈ H, (∀ j ∈ S, act (v*g) (basis P j) = basis P j) ∧
          form (basis P i) (act (v*g) (basis P i)) ≠ 0 := by
        by_cases ne : form (basis P i) (act (u*g) (basis P i)) = 0
        · obtain ⟨d,orth,a,b⟩ := intermediate S i out (u*g) fix
          obtain ⟨h,mem,fh,move⟩ := step all S d _ orth b
          refine ⟨h*u,H.mul_mem mem hu,fun j hj => ?_,?_⟩
          · rw [mul_assoc,act_mul,fix j hj,fh j hj]
          · rw [mul_assoc,act_mul,move,skew]
            have old : form (act (u*g) (basis P i)) (basis P i) = 0 := by
              rw [skew,ne,neg_zero]
            unfold form at old ⊢
            rw [add_dotProduct,old,zero_add]
            exact neg_ne_zero.mpr a
        exact ⟨u,hu,fix,ne⟩
      obtain ⟨v,hv,fv,ne⟩ := prep
      obtain ⟨h,mem,fh,move⟩ := correct all S i (v*g) fv ne
      refine ⟨h*v,H.mul_mem mem hv,fun j hj => ?_⟩
      rw [mul_assoc]
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact move
      · rw [act_mul,fv j hj,fh j hj]
  obtain ⟨u,hu,fixed⟩ := build Finset.univ
  have eq : u*g = 1 := by
    apply Subtype.ext
    apply Matrix.ext_of_mulVec_single
    intro i
    exact (fixed i (Finset.mem_univ _)).trans (act_one _).symm
  exact (eq_inv_of_mul_eq_one_right eq).symm ▸ H.inv_mem hu

theorem generate_shears (up : ∀ B : Matrix I I P, ∀ h : B.IsSymm, upper B h ∈ H)
    (lo : ∀ B : Matrix I I P, ∀ h : B.IsSymm, lower B h ∈ H) : H = ⊤ :=
  generate (all_transvections up lo)

end ACSP.Sp
