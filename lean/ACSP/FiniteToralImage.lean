import ACSP.ToralSemisimple
import ACSP.SimTorus

/-! # Fields of definition for smooth toral parameters in positive characteristic -/
namespace ACSP.Picard.Sim
open LocalInertia IntermediateField
open scoped Classical
noncomputable section
variable {k I : Type} [Field k] {t : ℕ} [Fact t.Prime]
    (F : Type) [Field F] [Finite F] [Algebra F k] [Algebra.IsAlgebraic F k]
    [Finite I] {η : Torus ℚ_[t] I →* kˣ}

include F in
theorem finite_character (lc : IsLocallyConstant η) : (Set.range η).Finite := by
  obtain ⟨S,cp,gen⟩ := generators t I
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp cp
  let Z := Set.range (fun x : S => (η x.val).val)
  have : Finite Z := ((lc.comp_continuous continuous_subtype_val).comp Units.val).range_finite.to_subtype
  let L := IntermediateField.adjoin F Z
  have : FiniteDimensional F L :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have : Finite L := Module.finite_of_finite F
  have mem (x : Torus ℚ_[t] I) : (η x).val ∈ L := by
    have h : x ∈ Submonoid.closure S := gen.symm ▸ Submonoid.mem_top x
    induction h using Submonoid.closure_induction with
    | mem y hy => exact IntermediateField.subset_adjoin F Z ⟨⟨y,hy⟩,rfl⟩
    | one => rw [map_one,Units.val_one]; exact L.one_mem
    | mul x y _ _ hx hy => rw [map_mul,Units.val_mul]; exact L.mul_mem hx hy
  apply Set.Finite.of_finite_image (f := Units.val) _ Units.val_injective.injOn
  apply (Set.finite_range (fun x : L => x.val)).subset
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  exact ⟨⟨_,mem x⟩,rfl⟩

include F in
theorem finite_toral_image (lc : IsLocallyConstant η) : (Set.range (toralImage η)).Finite := by
  let C := Set.range η
  have : Finite C := (finite_character F lc).to_subtype
  let f : C × (I → Fin 3 → C) → GroupAt k I :=
    fun a => diag (a.1.val,fun i j => (a.2 i j).val)
  apply (Set.finite_range f).subset
  rintro _ ⟨w,rfl⟩
  exact ⟨(⟨_,multiplierUnit (artin t w),rfl⟩,
    fun i j => ⟨_,diagonalUnit i j (artin t w),rfl⟩),rfl⟩

theorem toral_locally_constant (lc : IsLocallyConstant η) : IsLocallyConstant (toralImage η) :=
  (torusParameter_smooth lc).comp diag

omit [Finite I] in
theorem toral_ramified (wild : ∃ w ∈ weilWild t, torusParameter η w ≠ 1) :
    ∃ w : weil t, w.val.2 = 1 ∧ toralImage η w ≠ 1 := by
  obtain ⟨w,hw,ne⟩ := wild
  refine ⟨w,hw.2,fun e => ne ?_⟩
  apply Prod.ext
  · exact congrArg (fun g : GroupAt k I => g.1) e
  funext i j
  have h := congrArg (fun g : GroupAt k I => (g.2 i).val j j) e
  apply Units.ext
  change Matrix.diagonal (fun r => ((torusParameter η w).2 i r).val) j j =
    (1 : Matrix (Fin 3) (Fin 3) k) j j at h
  rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at h
  exact h

end
end ACSP.Picard.Sim
