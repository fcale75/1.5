import ACSP.CoefficientInvariants

/-! # Finite representatives of the integral units at a prescribed radius -/
namespace ACSP.OddDivision
open ClassSet Picard IsUltrametricDist Metric
noncomputable section
variable {D : Type} [NormedDivisionRing D] {δ : ℝ}

structure UnitReps (D : Type) [NormedDivisionRing D] (δ : ℝ) where
  I : Type
  [finite : Fintype I]
  rep : I → Dˣ
  norm : ∀ i, ‖(rep i).val‖ = 1
  cover : ∀ u : Dˣ, ‖u.val‖ = 1 → ∃ i, ‖u.val - (rep i).val‖ < δ
  sep : ∀ i j, ‖(rep i).val - (rep j).val‖ < δ → i = j

attribute [instance] UnitReps.finite
variable [IsUltrametricDist D]

theorem unit_reps [ProperSpace D] (pos : 0 < δ) : Nonempty (UnitReps D δ) := by
  classical
  let S := {u : D | ‖u‖ = 1}
  have cp : IsCompact S := by
    apply (isCompact_closedBall (0:D) 1).of_isClosed_subset
      (isClosed_eq continuous_norm continuous_const)
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact le_of_eq hx
  let f (x : D) := ball x δ
  have fin : (f '' S).Finite := by
    obtain ⟨t,_,ft,cov⟩ := Metric.finite_approx_of_totallyBounded cp.totallyBounded δ pos
    apply (ft.image f).subset
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,near⟩ := Set.mem_iUnion₂.mp (cov hx)
    exact ⟨z,hz,ball_eq_of_mem near⟩
  let I := ↥(f '' S)
  let _ : Fintype I := fin.fintype
  choose x hx eq using fun i : I => i.property
  have non (i) : x i ≠ 0 := norm_ne_zero_iff.mp ((show ‖x i‖ = 1 from hx i).trans_ne one_ne_zero)
  refine ⟨⟨I,fun i => Units.mk0 _ (non i),hx,?_,?_⟩⟩
  · intro u hu
    let i : I := ⟨f u.val,u.val,hu,rfl⟩
    refine ⟨i,?_⟩
    change ‖u.val - x i‖ < δ
    rw [← dist_eq_norm,← mem_ball]
    change u.val ∈ f (x i)
    rw [eq]
    exact mem_ball_self pos
  intro i j e
  have h : x i ∈ ball (x j) δ := by rw [mem_ball,dist_eq_norm]; exact e
  exact Subtype.ext ((eq i).symm.trans ((ball_eq_of_mem h).symm.trans (eq j)))

theorem UnitReps.permute (S : UnitReps D δ) (d : Dˣ) (hd : ‖d.val‖ = 1) :
    ∃ p : Equiv.Perm S.I, ∀ i, ‖(d * S.rep i).val - (S.rep (p i)).val‖ < δ := by
  choose f hf using fun i => S.cover (d * S.rep i) (by rw [Units.val_mul,norm_mul,hd,S.norm,one_mul])
  have inj : Function.Injective f := by
    intro i j eq
    have a := hf i
    rw [eq] at a
    have h := (norm_add_le_max _ _).trans_lt (max_lt a
      (show ‖(S.rep (f j)).val - (d * S.rep j).val‖ < δ by rw [norm_sub_rev]; exact hf j))
    rw [sub_add_sub_cancel,Units.val_mul,Units.val_mul,← mul_sub,norm_mul,hd,one_mul] at h
    exact S.sep i j h
  exact ⟨Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩,hf⟩

end
end ACSP.OddDivision
