import ACSP.HurwitzWitness

/-! # Invariant subspaces of the even finite Weil module

Choose the basis of point masses on pairs of opposite vectors.
One diagonal element separating a chosen pair of characters kills
one unwanted coordinate without killing the desired coordinate.
The Levi subgroup moves any nonzero pair to any other, and Fourier
transform sends the mass at the origin to a constant function.
-/
namespace ACSP.Hurwitz.Words
open Module
noncomputable section
variable {k I : Type} [Field k] {V : Rep.{0} k H} [Fintype I]
    (b : Basis I k V) (o : I)

structure Orbits : Prop where
  separate : ∀ i j : I, i ≠ j → ∃ (g : H) (a : I → k), a i ≠ a j ∧
    ∀ x r, b.repr (V.ρ g x) r = a r * b.repr x r
  move : ∀ i j : I, i ≠ o → j ≠ o → ∃ g : H, V.ρ g (b i) = b j
  fourier : ∃ (g : H) (i : I), i ≠ o ∧ b.repr (V.ρ g (b o)) i ≠ 0

variable {b o} (orb : Orbits b o) {U : Submodule k V} (inv : stable V U)

include orb inv in
theorem extract (u : V) (hu : u ∈ U) (i : I) (hi : b.repr u i ≠ 0) : b i ∈ U := by
  classical
  have cut (s : Finset I) : ∃ x ∈ U, b.repr x i ≠ 0 ∧
      ∀ j ∈ s, j ≠ i → b.repr x j = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨u,hu,hi,by simp⟩
    | @insert j s _ ih =>
      obtain ⟨x,hx,hit,van⟩ := ih
      by_cases eq : i = j
      · subst j
        exact ⟨x,hx,hit,by
          intro l hl ne
          exact van l ((Finset.mem_insert.mp hl).resolve_left ne) ne⟩
      obtain ⟨g,a,diff,act⟩ := orb.separate i j eq
      refine ⟨V.ρ g x - a j • x,U.sub_mem (inv g _ hx) (U.smul_mem _ hx),?_,?_⟩
      · simp only [map_sub,map_smul,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,act]
        rw [← sub_mul]
        exact mul_ne_zero (sub_ne_zero.mpr diff) hit
      intro l hl ne
      simp only [map_sub,map_smul,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,act]
      rcases Finset.mem_insert.mp hl with rfl | hs
      · rw [sub_self]
      rw [van l hs ne,mul_zero,mul_zero,sub_self]
  obtain ⟨x,hx,hit,van⟩ := cut Finset.univ
  have e : x = b.repr x i • b i := by
    apply b.repr.injective
    ext j
    by_cases eq : i = j
    · subst j; simp
    simp [eq,van j (Finset.mem_univ _) (Ne.symm eq)]
  rw [e] at hx
  have h := U.smul_mem (b.repr x i)⁻¹ hx
  rwa [inv_smul_smul₀ hit] at h

include orb inv in
theorem away (nz : U ≠ ⊥) (j : I) (hj : j ≠ o) : b j ∈ U := by
  obtain ⟨x,hx,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  have ex : ∃ i, b.repr x i ≠ 0 := by
    by_contra! h
    apply ne
    apply b.repr.injective
    ext i
    simp [h]
  obtain ⟨i,hi⟩ := ex
  have hit := extract orb inv x hx i hi
  have move (l : I) (hl : l ≠ o) (bl : b l ∈ U) : b j ∈ U := by
    obtain ⟨g,e⟩ := orb.move l j hl hj
    rw [← e]
    exact inv _ _ bl
  by_cases eq : i = o
  · subst i
    obtain ⟨g,l,hl,e⟩ := orb.fourier
    exact move l hl (extract orb inv _ (inv g _ hit) _ e)
  exact move i eq hit

include orb inv in
theorem full (hit : ∃ x ∈ U, b.repr x o ≠ 0) : U = ⊤ := by
  obtain ⟨x,hx,he⟩ := hit
  have nz : U ≠ ⊥ := by
    intro bot
    rw [bot] at hx
    exact he (by rw [show x = 0 from hx]; simp)
  apply top_unique
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  by_cases eq : i = o
  · subst i; exact extract orb inv x hx o he
  exact away orb inv nz i eq

include orb inv in
theorem codimension (nz : U ≠ ⊥) : finrank k V - 1 ≤ finrank k U := by
  have : FiniteDimensional k V := Module.Finite.of_basis b
  have big : U ⊔ k ∙ b o = ⊤ := by
    apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases eq : i = o
    · subst i
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    exact Submodule.mem_sup_left (away orb inv nz i eq)
  have d := Submodule.finrank_sup_add_finrank_inf_eq U (k ∙ b o)
  rw [big,finrank_top,finrank_span_singleton (b.ne_zero o)] at d
  omega

end
end ACSP.Hurwitz.Words
