import ACSP.CurveOddFamily

/-! # The lattice before the change of polarization -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter Inversion Sp
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
variable {F I J : Type} [Field F] [NumberField F] [Fintype I] [Fintype J]
open HamiltonCurve
open scoped Classical
variable {k : Type} [Field k] [CharP k 2]

namespace OddFamily
variable (u : ∀ v : OddPlace F, I ⊕ I → (FieldAt v)ˣ)
    (v : OddPlace F)
local notation "Kᵥ" => FieldAt v


def unscale : Vec I Kᵥ ≃+ Vec I Kᵥ where
  toFun x i := (u v i).val * x i
  invFun x i := (u v i).inv * x i
  left_inv x := funext fun i => by dsimp only; rw [← mul_assoc,Units.inv_val,one_mul]
  right_inv x := funext fun i => by dsimp only; rw [← mul_assoc,Units.val_inv,one_mul]
  map_add' x y := funext fun i => mul_add _ _ _

def lattice : AddSubgroup (Vec I Kᵥ) :=
  (standardGroup v).comap (unscale u v).toAddMonoidHom

omit [Fintype I] in
theorem compact : IsCompact (lattice u v : Set (Vec I Kᵥ)) := by
  have ct : Continuous (unscale u v).symm := continuous_pi fun i =>
    continuous_const.mul (continuous_apply i)
  have eq : (lattice u v : Set (Vec I Kᵥ)) =
      (unscale u v).symm '' (standardGroup (I := I) v : Set (Vec I Kᵥ)) := by
    ext x
    constructor
    · intro h
      exact ⟨unscale u v x,h,(unscale u v).symm_apply_apply _⟩
    · rintro ⟨y,hy,rfl⟩
      change unscale u v ((unscale u v).symm y) ∈ standardGroup v
      rwa [AddEquiv.apply_symm_apply]
  rw [eq]
  exact (standard_compact v).image ct

theorem isOpen_lattice : IsOpen (lattice u v : Set (Vec I Kᵥ)) := by
  have ct : Continuous (unscale u v) := continuous_pi fun i =>
    continuous_const.mul (continuous_apply i)
  exact (standard_open v).preimage ct

omit [Fintype I] in
theorem lattice_eq (h : ∀ i, (u v i).val ∈ ringAt v ∧ (u v i).inv ∈ ringAt v) :
    lattice u v = standardGroup v := by
  ext x
  change (∀ i, (u v i).val * x i ∈ ringAt v) ↔ ∀ i, x i ∈ ringAt v
  refine ⟨fun hx i => ?_,fun hx i => (ringAt v).mul_mem (h i).1 (hx i)⟩
  simpa only [← mul_assoc,Units.inv_val,one_mul] using (ringAt v).mul_mem (h i).2 (hx i)

end OddFamily

end
end ACSP.Arithmetic.HamiltonSplit

