import ACSP.RegularToralParameter

/-! # Complete reducibility of a split toral parameter

Each linear factor acts diagonally. Extend a subspace disjoint from a
given invariant subspace by a coordinate line outside their sum.
-/
namespace ACSP.Picard.Sim
open Matrix LocalInertia
open scoped Matrix
noncomputable section

variable {k I : Type} [Field k] {t : ℕ} [Fact t.Prime]

/-- For a product of general linear groups, semisimplicity is complete
reducibility in each standard representation. The multiplier is a character. -/
def semisimpleParameter (φ : weil t →* GroupAt k I) : Prop :=
  ∀ i (U : Submodule k (Fin 3 → k)),
    (∀ w, ∀ x ∈ U, ((φ w).2 i).val *ᵥ x ∈ U) →
    ∃ V : Submodule k (Fin 3 → k), IsCompl U V ∧
      ∀ w, ∀ x ∈ V, ((φ w).2 i).val *ᵥ x ∈ V

theorem diagonal_complement {J : Type} [Fintype J] [DecidableEq J]
    (U : Submodule k (J → k)) :
    ∃ V : Submodule k (J → k), IsCompl U V ∧
      ∀ a : J → k, ∀ x ∈ V, diagonal a *ᵥ x ∈ V := by
  classical
  let inv := fun V : Submodule k (J → k) =>
    ∀ a : J → k, ∀ x ∈ V, diagonal a *ᵥ x ∈ V
  suffices step : ∀ W : Submodule k (J → k), Disjoint U W → inv W →
      ∃ V : Submodule k (J → k), IsCompl U V ∧ inv V by
    exact step ⊥ disjoint_bot_right (by intro a x hx; rw [show x = 0 from hx,mulVec_zero]; exact zero_mem _)
  intro W
  induction W using WellFoundedGT.induction with
  | ind W ih =>
    intro dis stable
    by_cases h : U ⊔ W = ⊤
    · exact ⟨W,⟨dis,codisjoint_iff.mpr h⟩,stable⟩
    have ex : ∃ j, Pi.basisFun k J j ∉ U ⊔ W := by
      by_contra! hall
      apply h
      apply top_unique
      rw [← (Pi.basisFun k J).span_eq]
      exact Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact hall j)
    obtain ⟨j,hj⟩ := ex
    let e := Pi.basisFun k J j
    let L := Submodule.span k {e}
    have mem : e ∈ L := Submodule.subset_span (Set.mem_singleton e)
    apply ih (W ⊔ L) (lt_of_le_of_ne le_sup_left ?_)
    · apply Submodule.disjoint_def.mpr
      intro x hx hx'
      obtain ⟨w,hw,z,hz,rfl⟩ := Submodule.mem_sup.mp hx'
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
      by_cases hc : c = 0
      · simp only [hc,zero_smul,add_zero] at hx ⊢
        exact Submodule.disjoint_def.mp dis _ hx hw
      exfalso
      apply hj
      apply ((U ⊔ W).smul_mem_iff hc).mp
      exact Submodule.mem_sup.mpr ⟨_,hx,-w,W.neg_mem hw,by abel⟩
    · intro a x hx
      obtain ⟨w,hw,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
      rw [mulVec_add,mulVec_smul]
      have eigen : diagonal a *ᵥ e = a j • e := by
        funext i
        rw [mulVec_diagonal]
        by_cases h : i = j <;> simp [e,Pi.basisFun_apply,h]
      rw [eigen]
      exact Submodule.mem_sup.mpr ⟨_,stable a w hw,_,L.smul_mem c (L.smul_mem _ mem),rfl⟩
    intro eq
    have he : e ∈ W := eq.symm ▸ (show e ∈ W ⊔ L from (show L ≤ W ⊔ L from le_sup_right) mem)
    exact hj ((show W ≤ U ⊔ W from le_sup_right) he)

theorem toral_semisimple (η : Torus ℚ_[t] I →* kˣ) : semisimpleParameter (toralImage η) := by
  intro i U _
  obtain ⟨V,h,c⟩ := diagonal_complement U
  exact ⟨V,h,fun w => c (fun j => ((torusParameter η w).2 i j).val)⟩

end
end ACSP.Picard.Sim
