import ACSP.CuspidalParameters

/-! # Decomposing a finite group action into irreducible subspaces -/
namespace ACSP.ClassSet
open Module Weil
noncomputable section
variable {G E K : Type} [Group G] [Field K] [CharZero K] [AddCommGroup E] [Module K E]
    {ω : G →* E ≃ₗ[K] E} {W : Submodule K E}


theorem average_projection [Fintype G] (stable : Stable ω W) :
    ∃ p : E →ₗ[K] E, (∀ x, p x ∈ W) ∧ (∀ x ∈ W, p x = x) ∧
      ∀ g x, p (ω g x) = ω g (p x) := by
  obtain ⟨Z,h⟩ := W.exists_isCompl
  let f := W.subtype.comp (W.projectionOnto Z h)
  have proj (x : E) (hx : x ∈ W) : f x = x :=
    congrArg Subtype.val (Submodule.projectionOnto_apply_left h (⟨x,hx⟩ : W))
  let p (g : G) := (ω g⁻¹).toLinearMap.comp (f.comp (ω g).toLinearMap)
  let a : K := Fintype.card G
  have ne : a ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  refine ⟨a⁻¹ • ∑ g : G, p g,?_,?_,?_⟩
  · intro x
    rw [LinearMap.smul_apply,LinearMap.sum_apply]
    exact W.smul_mem _ (W.sum_mem fun g _ => stable g⁻¹ _ (W.projectionOnto Z h _).property)
  · intro x hx
    have fixed (g : G) : p g x = x := by
      change ω g⁻¹ (f (ω g x)) = x
      rw [proj _ (stable g x hx),← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one]
      rfl
    rw [LinearMap.smul_apply,LinearMap.sum_apply]
    simp only [fixed,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul K]
    exact inv_smul_smul₀ ne _
  intro g x
  rw [LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.sum_apply,
    map_smul,map_sum]
  congr 1
  apply Fintype.sum_equiv (Equiv.mulRight g)
  intro t
  change ω t⁻¹ (f (ω t (ω g x))) = ω g (ω (t*g)⁻¹ (f (ω (t*g) x)))
  rw [← LinearEquiv.mul_apply,← map_mul,← LinearEquiv.mul_apply,← map_mul,mul_inv_rev,
    mul_inv_cancel_left]

theorem finite_constituents [FiniteDimensional K E] [Finite ω.range]
    (stable : Stable ω W) (M : Submodule K E)
    (test : ∀ U ≤ W, Stable ω U → (∀ V ≤ U, Stable ω V → V ≠ ⊥ → V = U) → U ≤ M) :
    W ≤ M := by
  classical
  let := Fintype.ofFinite ω.range
  induction W using (wellFounded_lt (α := Submodule K E)).induction with
  | h W ih =>
    by_cases simple : ∀ V ≤ W, Stable ω V → V ≠ ⊥ → V = W
    · exact test W le_rfl stable simple
    push Not at simple
    obtain ⟨V,sub,st,ne,sm⟩ := simple
    have left := ih V (lt_of_le_of_ne sub sm) st
      (fun U inc => test U (inc.trans sub))
    have vs : Stable ω.range.subtype V := by
      rintro ⟨_,g,rfl⟩
      exact st g
    obtain ⟨p,mem,fixed,comm⟩ := average_projection vs
    have lt : W ⊓ p.ker < W := by
      refine lt_of_le_not_ge inf_le_left ?_
      intro le
      obtain ⟨x,hx,nz⟩ := (Submodule.ne_bot_iff _).mp ne
      exact nz ((fixed x hx).symm.trans (LinearMap.mem_ker.mp (le (sub hx)).2))
    have ks : Stable ω (W ⊓ p.ker) := by
      intro g x hx
      refine ⟨stable g _ hx.1,LinearMap.mem_ker.mpr ?_⟩
      exact (comm (ω.rangeRestrict g) x).trans (by rw [LinearMap.mem_ker.mp hx.2,map_zero])
    have right := ih _ lt ks (fun U inc => test U (inc.trans inf_le_left))
    intro x hx
    have hz : x - p x ∈ p.ker := by rw [LinearMap.mem_ker,map_sub,fixed _ (mem x),sub_self]
    exact sub_add_cancel x (p x) ▸ M.add_mem (right ⟨W.sub_mem hx (sub (mem x)),hz⟩) (left (mem x))

end
end ACSP.ClassSet
