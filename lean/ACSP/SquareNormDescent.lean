import ACSP.BinaryNormClasses

/-! # Descent of a square class with square norm -/
namespace ACSP.QuadraticForms
noncomputable section

open SquareClasses
variable {F : Type} [Field F] {d : F} [Fact (∀ r : F, r^2 ≠ d+0*r)]
local notation "E" => QuadraticAlgebra F d 0
local notation "ι" => algebraMap F (E)
local notation "j" => fieldClasses (ι)
local notation "N" => QuadraticAlgebra.norm (R := F) (a := d) (b := 0)
local notation "ν" => onClasses (Units.map (N))

theorem defining_class (a : Fˣ) (e : a.val = d) :
    squareClass F a ≠ 1 ∧ j (squareClass F a) = 1 := by
  constructor
  · intro h
    obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp ((class_one _).mp h)
    exact (Fact.out : ∀ r : F, r^2 ≠ d+0*r) r (by rw [← hr,e,zero_mul,add_zero])
  · apply (class_one (Units.map (ι).toMonoidHom a)).mpr
    change IsSquare ((ι) a.val)
    refine ⟨QuadraticAlgebra.omega,?_⟩
    rw [e,QuadraticAlgebra.omega_mul_omega_eq_algebraMap,map_zero,zero_mul,add_zero]

theorem binary_range : (ν).range = binaryClasses d := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective _ x
    exact ⟨Units.map (N) y,⟨y,rfl⟩,rfl⟩
  · rintro _ ⟨_,⟨y,rfl⟩,rfl⟩
    exact ⟨squareClass (E) y,rfl⟩

variable [CharZero F]

/-- If the norm of x is t², then (x+t)² = x (Tr x + 2t).
Changing the sign of t if necessary makes the last factor nonzero. -/
theorem descend_class : (ν).ker ≤ (j).range := by
  intro y hy
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ y
  have ht := (class_one (Units.map (N) x)).mp hy
  obtain ⟨t,h⟩ := (isSquare_iff_exists_sq _).mp ht
  have nt : t ≠ 0 := fun e => (Units.map (N) x).ne_zero (by rw [h,e]; simp)
  change (N) x.val = t^2 at h
  let tr := QuadraticAlgebra.trace x.val
  have choice : ∃ u : F, (N) x.val = u^2 ∧ tr + 2*u ≠ 0 := by
    by_cases z : tr + 2*t = 0
    · refine ⟨-t,by rw [neg_sq,h],fun q => nt ?_⟩
      linear_combination (z-q)/4
    exact ⟨t,h,z⟩
  obtain ⟨u,hu,nz⟩ := choice
  let c := Units.mk0 (tr + 2*u) nz
  have iden : (x.val+(ι) u)^2 = x.val * (ι) c.val := by
    change _ = x.val * (ι) (QuadraticAlgebra.trace x.val + 2*u)
    rw [add_sq,QuadraticAlgebra.sq_eq_trace_smul_sub_norm,hu,Algebra.smul_def,
      map_pow,map_add,map_mul,map_ofNat]
    ring
  let w := Units.map (ι).toMonoidHom c
  have z := (class_one (x*w)).mpr ((isSquare_iff_exists_sq _).mpr ⟨_,iden.symm⟩)
  rw [map_mul] at z
  refine ⟨(squareClass F c)⁻¹,?_⟩
  rw [map_inv]
  exact (eq_inv_of_mul_eq_one_left z).symm

end
end ACSP.QuadraticForms

