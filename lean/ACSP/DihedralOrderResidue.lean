import ACSP.DihedralOrderAtPrime

/-! # Four integral coordinates give all two by two matrices after reduction -/
namespace ACSP.Hermitian.Orders
open Module Submodule Matrix
open scoped Matrix
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D]
    {p : ℕ} [Fact p.Prime]

variable (B : QuaternionModel ℚ D) (S : Subalgebra ℤ D)

omit [StarRing D] in
theorem order_lattice (ord : IsOrder S) : Submodule.IsLattice ℚ S.toSubmodule where
  fg := ord.1
  span_eq_top := by
    apply top_unique
    intro x _
    obtain ⟨z,nz,hz⟩ := ord.2 x
    have h := Submodule.smul_mem (Submodule.span ℚ (S.toSubmodule : Set D))
      (z : ℚ)⁻¹ (Submodule.subset_span (show z • x ∈ (S.toSubmodule : Set D) from hz))
    rwa [← Int.cast_smul_eq_zsmul ℚ,inv_smul_smul₀ (Int.cast_ne_zero.mpr nz)] at h

include B in
theorem order_basis (ord : IsOrder S) : Nonempty (Basis (Fin 4) ℤ S) := by
  have := order_lattice S ord
  have eq : finrank ℤ S.toSubmodule = finrank ℚ D := by
    unfold Module.finrank
    rw [Submodule.IsLattice.rank' ℚ S.toSubmodule]
  exact ⟨finBasisOfFinrankEq ℤ S.toSubmodule (eq.trans (Trace.quaternion_rank (B := B)))⟩

theorem reduction_surjective {M : Type} [AddCommGroup M] (b : Basis (Fin 4) ℤ M)
    (r : M →+ Matrix (Fin 2) (Fin 2) (ZMod p))
    (ker : ∀ x, r x = 0 → ∃ y, x = p • y) : Function.Surjective r := by
  let lift := fun x : Fin 4 → ZMod p => b.equivFun.symm (fun i => ((x i).val : ℤ))
  have coord (x : Fin 4 → ZMod p) (i : Fin 4) : (b.equivFun (lift x) i : ZMod p) = x i := by
    unfold lift
    rw [LinearEquiv.apply_symm_apply,Int.cast_natCast,ZMod.natCast_zmod_val]
  have inj : Function.Injective (r ∘ lift) := by
    intro x y e
    obtain ⟨z,hz⟩ := ker (lift x - lift y) (by rw [map_sub,sub_eq_zero]; exact e)
    funext i
    have eq := congrArg (fun w => (b.equivFun w i : ZMod p)) hz
    simpa only [map_sub,map_nsmul,Pi.sub_apply,Pi.smul_apply,Int.cast_sub,nsmul_eq_mul,
      Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul,coord,sub_eq_zero] using eq
  have card : Fintype.card (Fin 4 → ZMod p) =
      Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    change _ = Fintype.card (Fin 2 → Fin 2 → ZMod p)
    simp [← pow_mul]
  exact Function.Surjective.of_comp
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,card⟩).2

end
end ACSP.Hermitian.Orders
