import ACSP.ParityLocalForms
import ACSP.QuadraticArtin

/-! # The mod 2 determinant from almost all Frobenius polynomials -/
namespace ACSP.FiniteIdeles
open Matrix Filter OddDivision NumberField IsDedekindDomain
noncomputable section
variable {F K k : Type} [Field F] [NumberField F] [NormedField K] [IsUltrametricDist K]
    [CharZero K] [Field k] [CharP k 2]
    {ρ : Galois F →* GL (Fin 2) (order K)}

theorem residual_determinant (C : Reciprocity F) (σ : order K →+* k)
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (good : ∀ᶠ v in cofinite, (ρ (C.frob v)).val.det.val = (v.asIdeal.absNorm : K)) :
    ∀ g, σ (ρ g).val.det = 1 := by
  have cont : Continuous (fun g => (ρ g).val.det.val) := by
    simp only [det_fin_two]
    exact ((continuous_subtype_val.comp (ct 0 0)).mul
      (continuous_subtype_val.comp (ct 1 1))).sub
      ((continuous_subtype_val.comp (ct 0 1)).mul (continuous_subtype_val.comp (ct 1 0)))
  let S := {g : Galois F | ‖(ρ g).val.det.val - 1‖ ≤ ‖(2 : K)‖}
  have closed : IsClosed S := isClosed_le (cont.sub continuous_const).norm continuous_const
  have sub : {g | ∃ v, (ρ (C.frob v)).val.det.val = (v.asIdeal.absNorm : K) ∧
      IsConj g (C.frob v)} ⊆ S := by
    rintro g ⟨v,hv,hg⟩
    have e := (GeneralLinearGroup.det.comp ρ).map_isConj hg
    have eq : (ρ g).val.det = (ρ (C.frob v)).val.det := congrArg Units.val (isConj_iff_eq.mp e)
    have val : (ρ g).val.det = (v.asIdeal.absNorm : order K) :=
      Subtype.ext (by rw [eq,hv,Subring.coe_natCast])
    have nz : σ (ρ g).val.det ≠ 0 :=
      (Units.map σ.toMonoidHom (GeneralLinearGroup.det (ρ g))).ne_zero
    have odd : Odd v.asIdeal.absNorm := by
      by_contra! hn
      obtain ⟨a,ha⟩ := Nat.not_odd_iff_even.mp hn
      apply nz
      rw [val,ha,← two_mul,Nat.cast_mul,Nat.cast_ofNat,map_mul,map_ofNat,CharTwo.two_eq_zero,zero_mul]
    obtain ⟨a,ha⟩ := odd
    change ‖(ρ g).val.det.val - 1‖ ≤ _
    rw [val,ha,Subring.coe_natCast,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,
      Nat.cast_mul,Nat.cast_ofNat,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (show ‖(a : K)‖ ≤ 1 from
      by simpa only [Subring.coe_natCast] using (show ‖(a : order K).val‖ ≤ 1 from (a : order K).property))
  intro g
  have le : ‖(ρ g).val.det.val - 1‖ ≤ ‖(2 : K)‖ :=
    closure_minimal sub closed (C.toFrobeniusPlaces.dense good g)
  have ne : (2 : K) ≠ 0 := two_ne_zero
  let a : order K := ⟨((ρ g).val.det.val - 1) / 2,by
    change ‖((ρ g).val.det.val - 1) / 2‖ ≤ 1
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr ne)).mpr le⟩
  have h : (ρ g).val.det - 1 = a * 2 :=
    Subtype.ext (by
      change (ρ g).val.det.val - 1 = a.val * (order K).subtype 2
      rw [map_ofNat]
      exact (div_mul_cancel₀ _ ne).symm)
  apply sub_eq_zero.mp
  rw [← map_one σ,← map_sub,h,map_mul,map_ofNat,CharTwo.two_eq_zero,mul_zero]

end
end ACSP.FiniteIdeles
