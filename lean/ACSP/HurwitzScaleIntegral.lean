import ACSP.HurwitzScaleLocal

/-! # Right multiplication by a unit preserves the standard lattice stabilizer -/
namespace ACSP.Arithmetic.LocalIsometry
open Hermitian Hermitian.QuaternionModel Module Topology
noncomputable section
variable {K D I : Type} [Field K] [Ring D] [StarRing D] [Algebra K D]
    [Fintype I] [DecidableEq I] (B : QuaternionModel K D) (d : I → Kˣ)
    (b : Dˣ) {s : Kˣ} (norm : b.val * star b.val = algebraMap K D s.val)
local notation "V" => (I → D)
local notation "G" => LocalIsometry B d

variable (U : Set D) (prod : ∀ x ∈ U, ∀ y ∈ U, x*y ∈ U)
    (val : b.val ∈ U) (inv : b.inv ∈ U)

include prod val inv in
omit [DecidableEq I] in
theorem scale_vectors (g : G) :
    Set.MapsTo (act (scaleEquiv B d b norm g)) (vectors I U) (vectors I U) ↔
      Set.MapsTo (act g) (vectors I U) (vectors I U) := by
  constructor
  · intro h x hx i
    have t := h (x := fun j => x j * b.val) (fun j => prod _ (hx j) _ val) i
    rw [scale_apply] at t
    simp only [mul_assoc,b.val_inv,mul_one] at t
    simpa only [mul_assoc,b.val_inv,mul_one] using prod _ t _ inv
  intro h x hx i
  rw [scale_apply]
  exact prod _ (h (x := fun j => x j * b.inv) (fun j => prod _ (hx j) _ inv) i) _ val

include prod val inv in
omit [DecidableEq I] in
theorem scale_integral (g : G) :
    scaleEquiv B d b norm g ∈ stabilizer B d U ↔ g ∈ stabilizer B d U := by
  change (_ ∧ Set.MapsTo (act (scaleEquiv B d b norm g)⁻¹) _ _) ↔ (_ ∧ _)
  rw [← map_inv]
  exact and_congr (scale_vectors B d b norm U prod val inv g)
    (scale_vectors B d b norm U prod val inv g⁻¹)

end
end ACSP.Arithmetic.LocalIsometry
