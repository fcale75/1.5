import ACSP.DihedralBundleIsogeny

/-! # Integrality of the quaternionic trace

For x in a finite subring over the integers, the scalar x + star x
stabilizes the lattice of products a * star b. This proves integrality
before we know that the subring is stable under conjugation.
-/
namespace ACSP.Hermitian.Orders
open Module Submodule
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D]

variable (B : QuaternionModel ℚ D) (S : Subalgebra ℤ D)

def conjugation (D : Type) [DivisionRing D] [StarRing D] : D →ₗ[ℤ] D :=
  (starAddEquiv : D ≃+ D).toAddMonoidHom.toIntLinearMap

def products := S.toSubmodule * S.toSubmodule.map (conjugation D)

omit [Algebra ℚ D] in
theorem product_mem {a b : D} (ha : a ∈ S) (hb : b ∈ S) :
    a * star b ∈ products S :=
  Submodule.mul_mem_mul (M := S.toSubmodule) (N := S.toSubmodule.map (conjugation D))
    ha ⟨b,hb,rfl⟩

omit [Algebra ℚ D] in
theorem products_nonzero : products S ≠ ⊥ := by
  have h := product_mem S S.one_mem S.one_mem
  intro e
  rw [e,star_one,one_mul,Submodule.mem_bot] at h
  exact one_ne_zero h

theorem trace_stable {x : D} (hx : x ∈ S) {t : ℚ} (tr : algebraMap ℚ D t = x + star x)
    (y : D) (hy : y ∈ products S) : t • y ∈ products S := by
  refine Submodule.mul_induction_on (M := S.toSubmodule)
    (N := S.toSubmodule.map (conjugation D)) (C := fun z => t • z ∈ products S)
    hy ?_ (fun a b ha hb => by
      rw [Algebra.smul_def,mul_add,← Algebra.smul_def,← Algebra.smul_def]
      exact (products S).add_mem ha hb)
  rintro a ha _ ⟨b,hb,rfl⟩
  change t • (a * star b) ∈ _
  rw [Algebra.smul_def,← mul_assoc,Algebra.commutes,tr,mul_add,add_mul,
    mul_assoc a (star x),← star_mul]
  exact (products S).add_mem (product_mem S (S.mul_mem ha hx) hb)
    (product_mem S ha (S.mul_mem hb hx))

include B in
theorem integral_trace (fg : S.toSubmodule.FG) {x : D} (hx : x ∈ S) :
    ∃ z : ℤ, x + star x = (z : D) := by
  obtain ⟨t,tr⟩ := B.fixed (show star (x + star x) = x + star x by
    rw [star_add,star_star,add_comm])
  have h := isIntegral_of_smul_mem_submodule (products S) (products_nonzero S)
    (fg.mul (fg.map (conjugation D))) t (trace_stable S hx tr)
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact ⟨z,by rw [← tr,← hz,algebraMap_int_eq,Int.coe_castRingHom,map_intCast]⟩

include B in
theorem conjugate_mem (fg : S.toSubmodule.FG) {x : D} (hx : x ∈ S) : star x ∈ S := by
  obtain ⟨z,hz⟩ := integral_trace B S fg hx
  have h := S.sub_mem (S.intCast_mem z) hx
  rwa [← hz,add_sub_cancel_left] at h

end
end ACSP.Hermitian.Orders
