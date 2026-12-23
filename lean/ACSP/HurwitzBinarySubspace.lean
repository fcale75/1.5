import ACSP.HurwitzHeckeEigen

/-! # Counting binary characters inside a specified space modulo a second space -/
namespace ACSP.CubicDescent
open Module
noncomputable section
variable {k V N : Type} [Field k] [CharP k 2] [AddCommGroup V] [Module k V] [Group N]

theorem subspace_bound [FiniteDimensional k V] (c : N → V) (add : ∀ x y, c (x*y) = c x + c y)
    (C E : Submodule F (Characters N)) [FiniteDimensional F (Characters N)]
    (belongs : ∀ f : Characters N, (∃ l : V →+ F, ∀ n : N, f (.ofMul n) = l (c n)) → f ∈ E)
    (s : Set N) (zero : ∀ f ∈ C, ∀ x ∈ s, f (.ofMul x) = 0)
    (t : k) (nz : t ≠ 0) (ne : t ≠ 1) (mul : ∀ x ∈ s, ∃ y ∈ s, c y = t • c x) :
    2 * finrank k (Submodule.span k (c '' s)) ≤ finrank F (E.map C.mkQ) := by
  classical
  let : Module F V := Module.compHom V (ZMod.castHom (dvd_refl 2) k)
  obtain ⟨b,sub,eq,ind⟩ := exists_linearIndependent k (c '' s)
  have : Finite b := ind.finite
  let : Fintype b := Fintype.ofFinite b
  have pairs (i : b) : ∃ x ∈ s, ∃ y ∈ s, c x = i.val ∧ c y = t • i.val := by
    obtain ⟨x,hx,e⟩ := sub i.property
    obtain ⟨y,hy,d⟩ := mul x hx
    exact ⟨x,hx,y,hy,e,by rw [d,e]⟩
  choose x hx y hy ex ey using pairs
  let w (i : b × Bool) : N := if i.2 then y i.1 else x i.1
  have hw (i : b × Bool) : w i ∈ s := by unfold w; split <;> [apply hy; apply hx]
  have lin : LinearIndependent F (c ∘ w) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let a := ZMod.castHom (dvd_refl 2) k
    rw [Fintype.sum_prod_type] at hg
    simp only [Fintype.sum_bool, Function.comp_apply, w, Bool.false_eq_true,
      ↓reduceIte, ex, ey] at hg
    change ∑ i : b, (a (g (i,true)) • t • i.val + a (g (i,false)) • i.val) = 0 at hg
    simp only [smul_smul, ← add_smul] at hg
    have z := Fintype.linearIndependent_iff.mp ind
      (fun i : b => a (g (i,true)) * t + a (g (i,false))) hg
    rintro ⟨i,(_|_)⟩
    · exact (scalar_pair t nz ne _ _ (z i)).2
    exact (scalar_pair t nz ne _ _ (z i)).1
  let ev : Characters N →ₗ[F] (b × Bool → F) :=
    { toFun := fun f i => f (.ofMul (w i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hC : C ≤ ev.ker := fun f hf => LinearMap.mem_ker.mpr (funext fun i => zero f hf _ (hw i))
  let q := (C.liftQ ev hC).comp (E.map C.mkQ).subtype
  have sur : Function.Surjective q := by
    intro r
    obtain ⟨l,hl⟩ := interpolate lin r
    let f : Characters N :=
      { toFun := fun a => l (c a.toMul)
        map_zero' := by
          have e := add 1 1
          rw [one_mul] at e
          have o : c 1 = 0 := (add_left_cancel ((add_zero _).trans e)).symm
          change l (c 1) = 0
          rw [o,map_zero]
        map_add' := fun a b => by
          change l (c (a.toMul * b.toMul)) = _
          rw [add,map_add] }
    exact ⟨⟨C.mkQ f, f,belongs f ⟨l.toAddMonoidHom,fun _ => rfl⟩,rfl⟩,funext hl⟩
  have h := LinearMap.finrank_le_finrank_of_surjective sur
  rw [finrank_pi,Fintype.card_prod,Fintype.card_bool,mul_comm] at h
  have r : Set.range (Subtype.val : b → V) = b := by ext; simp
  have d := finrank_span_eq_card ind
  rw [r, eq] at d
  rw [d]
  exact h

end
end ACSP.CubicDescent
