import ACSP.LocalTraceReduction

/-! # A sum of two characters on a dense subgroup

The trace is continuous on the ambient group. If the two characters
differ at w, solve for the first using the traces at g and wg. If they
coincide, take half the trace. Multiplicativity extends by density.
This does not require completeness of the coefficient field.
-/
namespace ACSP.TwoLines
noncomputable section
variable {G W K : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group W] [NormedField K] [CharZero K]
    {j : W →* G} {t : G → K} {α β : W →* Kˣ}

omit [CharZero K] in
theorem continuous_character (dense : DenseRange j) {a : G → K} (ct : Continuous a)
    (agree : ∀ w, a (j w) = (α w).val) :
    ∃ A : G →* Kˣ, (∀ g, (A g).val = a g) ∧ A.comp j = α := by
  have one : a 1 = 1 := by simpa using agree 1
  have mul : (fun z : G × G => a (z.1*z.2)) = (fun z : G × G => a z.1 * a z.2) := by
    apply (dense.prodMap dense).equalizer (ct.comp (continuous_fst.mul continuous_snd))
      ((ct.comp continuous_fst).mul (ct.comp continuous_snd))
    funext z
    change a (j z.1*j z.2) = a (j z.1)*a (j z.2)
    rw [← map_mul,agree,agree,agree,map_mul,Units.val_mul]
  let u : G →* K := ⟨⟨a,one⟩,fun x y => congrFun mul (x,y)⟩
  exact ⟨u.toHomUnits,fun _ => rfl,MonoidHom.ext fun w => Units.ext (agree w)⟩

theorem dense_trace_characters (dense : DenseRange j) (ct : Continuous t)
    (tr : ∀ w, t (j w) = (α w).val + (β w).val) :
    ∃ A B : G →* Kˣ, A.comp j = α ∧ B.comp j = β ∧
      ∀ g, t g = (A g).val + (B g).val := by
  have first : ∃ a : G → K, Continuous a ∧ ∀ w, a (j w) = (α w).val := by
    by_cases h : α = β
    · refine ⟨fun g => t g / 2,ct.div_const _,fun w => ?_⟩
      dsimp only
      rw [tr,h,← two_mul,mul_div_cancel_left₀ _ two_ne_zero]
    obtain ⟨w,hw⟩ := DFunLike.ne_iff.mp h
    have nz : (α w).val - (β w).val ≠ 0 := sub_ne_zero.mpr fun e => hw (Units.ext e)
    refine ⟨fun g => (t (j w*g) - (β w).val * t g) / ((α w).val - (β w).val),
      ((ct.comp (continuous_const.mul continuous_id)).sub (continuous_const.mul ct)).div_const _,
      fun x => ?_⟩
    dsimp only
    rw [← map_mul,tr,tr,map_mul,map_mul,Units.val_mul,Units.val_mul,div_eq_iff nz]
    ring
  obtain ⟨a,ca,ea⟩ := first
  obtain ⟨A,ha,ra⟩ := continuous_character dense ca ea
  have eb (w) : t (j w) - a (j w) = (β w).val := by rw [tr,ea,add_sub_cancel_left]
  obtain ⟨B,hb,rb⟩ := continuous_character dense (ct.sub ca) eb
  exact ⟨A,B,ra,rb,fun g => by rw [ha,hb,Pi.sub_apply,add_sub_cancel]⟩

end
end ACSP.TwoLines
