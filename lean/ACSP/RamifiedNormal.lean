import ACSP.TransvectionCenter
import ACSP.RamifiedPrime
import ACSP.FiniteHyperbolic
import ACSP.NormalForms

/-!
# The normal subgroup theorem at a ramified place

The norm theorem supplies an isotropic vector. Generation and simplicity
modulo the center are then purely algebraic.
-/
namespace ACSP.Arithmetic.RamifiedPrime
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain OddDivision
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} (r : RamifiedPrime B) (norm : B.NormTheorem)

include norm in
theorem normal (d : Fin 3 → Fˣ) : CentralOrFull (r.ramified.group d) := by
  apply Isotropic.normal
  obtain ⟨x,y,h,_⟩ := FiniteIsometries.hyperbolic (B := B) d r.v norm
    (show (0 : Fin 3) ≠ 1 by decide)
  have nx : x ≠ 0 := by
    intro e
    have one := h.2.2.1
    simp [e,QuaternionModel.hermitian] at one
  exact ⟨x,h.1,nx⟩

include norm in
theorem structure_at (d : Fin 3 → Fˣ) :
    Group.IsPerfect (r.ramified.group d) ∧
      IsSimpleGroup (r.ramified.group d ⧸ Subgroup.center (r.ramified.group d)) :=
  r.ramified.model.isometry_normal _ (r.normal norm d)

end ACSP.Arithmetic.RamifiedPrime
