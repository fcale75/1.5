import ACSP.DeligneCoordinates

/-! # The two coordinates and norm under change of real algebra -/
namespace ACSP.Picard.Sim.PEL
noncomputable section
open scoped TensorProduct
variable (S : Type) [CommRing S] [Algebra ℝ S]
local notation "Q" => QuadraticAlgebra S (-1) 0
local notation "Z" => S ⊗[ℝ] ℂ

def torusNorm : (Z) →* S :=
  QuadraticAlgebra.norm.comp (torusCoordinates S).toRingHom.toMonoidHom

theorem torusNorm_eq (z : Z) : torusNorm S z =
    (torusCoordinates S z).re ^ 2 + (torusCoordinates S z).im ^ 2 := by
  change QuadraticAlgebra.norm (torusCoordinates S z) = _
  simp [QuadraticAlgebra.norm_def,sq]

variable {S} {U : Type} [CommRing U] [Algebra ℝ U] (f : S →ₐ[ℝ] U)

def torusMap : (Z) →ₐ[ℝ] U ⊗[ℝ] ℂ :=
  Algebra.TensorProduct.map f (AlgHom.id ℝ ℂ)

theorem torusMap_coordinates (z : Z) : torusCoordinates U (torusMap f z) =
    ⟨f (torusCoordinates S z).re, f (torusCoordinates S z).im⟩ := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add,map_add,hx,hy,map_add]
    ext <;> simp
  | tmul x y =>
    change torusCoordinates U (f x ⊗ₜ[ℝ] y) = _
    rw [torusCoordinates_tmul,torusCoordinates_tmul]
    ext <;> simp [AlgHom.commutes]

theorem torusMap_norm (z : Z) : torusNorm U (torusMap f z) = f (torusNorm S z) := by
  rw [torusNorm_eq,torusNorm_eq,torusMap_coordinates,map_add,map_pow,map_pow]

def torusUnits : (Z)ˣ →* (U ⊗[ℝ] ℂ)ˣ :=
  Units.map (torusMap f).toRingHom.toMonoidHom

theorem torusUnits_apply (z : (Z)ˣ) :
    (torusUnits f z).val = torusMap f z.val := rfl

end
end ACSP.Picard.Sim.PEL

