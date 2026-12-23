import ACSP.DihedralIsogenyStabilizer
import Mathlib.RingTheory.SimpleRing.Matrix

/-! # At a split prime every nonzero module killed by p detects the reduction -/
namespace ACSP.Hermitian.Orders
open Module Submodule
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D]

open Form.UnitPair.Frame NumberField IsDedekindDomain
variable {r : ℕ}
namespace AuxiliaryOrder
variable (A : AuxiliaryOrder D r)
open Matrix
open scoped Matrix.Module
variable {V : Type} [AddCommGroup V] [Module Dᵐᵒᵖ V]
    {H : Form Dᵐᵒᵖ V} {P : H.UnitPair} {m : ℕ} (F : P.Frame m)
local notation "J" => Fin 3 ⊕ Fin m
local notation "ι" => inclusion A.S

variable {T : Type} [AddCommGroup T] [Module A.S T] [Nontrivial T]
    (kill : ∀ x : T, A.p • x = 0)
    (red : A.S →+* Matrix (Fin 2) (Fin 2) (ZMod A.p)) (onto : Function.Surjective red)
    (ker : ∀ a, red a = 0 → ∃ y, a = A.p • y)

include kill onto ker in
theorem detect_torsion (a : A.S) (h : ∀ x : T, a • x = 0) : ∃ y, a = A.p • y := by
  have : Fact A.p.Prime := ⟨A.prime⟩
  let f := Module.toAddMonoidEnd A.S T
  have le : RingHom.ker red ≤ RingHom.ker f := by
    intro z hz
    obtain ⟨y,rfl⟩ := ker z (RingHom.mem_ker.mp hz)
    apply RingHom.mem_ker.mpr
    apply AddMonoidHom.ext
    intro t
    change (A.p • y) • t = 0
    rw [nsmul_eq_mul,mul_smul,Nat.cast_smul_eq_nsmul]
    exact kill _
  obtain ⟨s,hs⟩ := Function.surjective_iff_hasRightInverse.mp onto
  let ρ := red.liftOfRightInverse s hs ⟨f,le⟩
  obtain ⟨x,nx⟩ := exists_ne (0 : T)
  have : Nontrivial (AddMonoid.End T) := ⟨1,0,fun e => nx (DFunLike.congr_fun e x)⟩
  apply ker
  apply ρ.injective
  rw [map_zero]
  exact (red.liftOfRightInverse_comp_apply s hs ⟨f,le⟩ a).trans (AddMonoidHom.ext h)

include kill onto ker in
theorem split_stabilizer [CharZero D] (g : F.levelTwo (ι)) :
    g ∈ A.common F ↔ ∀ x : (J) → T, A.b • x = 0 →
      A.b • F.productAction (ι) T g x = 0 :=
  A.stabilizes_iff F kill (A.detect_torsion kill red onto ker) g

end AuxiliaryOrder
end
end ACSP.Hermitian.Orders
