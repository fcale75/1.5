import ACSP.DihedralInitialOrder

/-! # A single lattice containing every order above a given order -/
namespace ACSP.Hermitian.Orders
open Module Submodule
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D] {I : Type} (b : I → D)
    {S : Subalgebra ℤ D} (gen : Submodule.span ℤ (Set.range b) = S.toSubmodule)

def traceRows : D →ₗ[ℤ] (I → D) :=
  LinearMap.pi fun i => (LinearMap.id + conjugation D).comp (LinearMap.mulRight ℤ (b i))

def dual := (Submodule.pi Set.univ (fun _ : I => Submodule.span ℤ {(1 : D)})).comap
  (traceRows b)

include gen in
theorem rows_injective [CharZero D] (full : Full S) : Function.Injective (traceRows b) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  by_contra ne
  let f := (LinearMap.id + conjugation D).comp (LinearMap.mulLeft ℤ x)
  have le : S.toSubmodule ≤ f.ker := by
    rw [← gen]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (congrFun hx i)
  obtain ⟨z,nz,hz⟩ := full x⁻¹
  have h : f (z • x⁻¹) = 0 := LinearMap.mem_ker.mp (le hz)
  change x * (z • x⁻¹) + star (x * (z • x⁻¹)) = 0 at h
  rw [mul_smul_comm,mul_inv_cancel₀ ne,zsmul_eq_mul,mul_one,star_intCast,← two_mul] at h
  exact mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr nz) h

include gen in
theorem dual_finite [Finite I] [CharZero D] (full : Full S) : (dual b).FG := by
  let W := Submodule.pi Set.univ (fun _ : I => Submodule.span ℤ {(1 : D)})
  have fg : W.FG := Submodule.fg_pi fun _ => fg_span_singleton _
  have := isNoetherian_of_fg_of_noetherian W fg
  let j : dual b →ₗ[ℤ] W := (traceRows b).restrict (fun _ h => h)
  have inj : Function.Injective j := fun _ _ e =>
    Subtype.ext (rows_injective b gen full (congrArg Subtype.val e))
  exact Module.Finite.iff_fg.mp (Module.Finite.of_injective j inj)

variable [Algebra ℚ D] (B : QuaternionModel ℚ D)
include gen B in
theorem dual_bound {T : Subalgebra ℤ D} (fg : T.toSubmodule.FG) (le : S ≤ T) :
    T.toSubmodule ≤ dual b := by
  intro x hx
  refine Submodule.mem_pi.mpr ?_
  intro i _
  have mem : b i ∈ S.toSubmodule := gen ▸ Submodule.subset_span (Set.mem_range_self i)
  obtain ⟨z,hz⟩ := integral_trace B T fg (T.mul_mem hx (le mem))
  exact Submodule.mem_span_singleton.mpr ⟨z,by rw [zsmul_eq_mul,mul_one]; exact hz.symm⟩

end
end ACSP.Hermitian.Orders
