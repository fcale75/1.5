import ACSP.FaithfulMatrixAction
import ACSP.TheoremC
import ACSP.DihedralCommutator
import ACSP.QuaternionActionModel
import ACSP.DihedralFromTrace

/-! # Comparing the integral congruence kernel with the one at the standard level -/
namespace ACSP.Arithmetic.Dihedral
open Hermitian Hermitian.QuaternionModel Module Kernel Topology
open NumberField IsDedekindDomain IntegralRows Principal
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
noncomputable section
variable {F E V : Type} [Field F] [NumberField F] [DivisionRing E] [StarRing E]
    [Algebra F E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    {B : QuaternionModel F E} {H : Form E V}
    {σ : F →+* ℝ} {u : V} {a : F} {m : ℕ} (sig : Signature H σ u a)
    (norm : B.NormTheorem) (dim : 3 + m = finrank E V)
    (A : Type) [CommRing A] [HopfAlgebra ℤ A] [Algebra.FiniteType ℤ A]
    (reg : AffineGroup.faithfulModel A (definingAction H))
local notation "I" => Fin 3 ⊕ Fin m
local notation "d" => sig.diagonal m
local notation "δ" => isometryDiagonal sig norm dim
local notation "box" => standardBox B (Fin 3 ⊕ Fin m) (sig.diagonal m)

include reg in
set_option maxHeartbeats 2100000 in
theorem faithful_kernel :
    Nonempty (AffineGroup.congruenceKernel A ≃ₜ*
      (congruence (δ) (box).level (box).level_compact).ker) := by
  have : CharZero E := (RingHom.charZero_iff (algebraMap F E).injective).mp inferInstance
  obtain ⟨T,ft,dt,b,t,eq⟩ := reg.identifies (fun _ _ _ => rfl)
  obtain ⟨e⟩ := AffineGroup.kernel_equiv A (basisModel H b) t eq
  have left := basisModel_defining H b
  have right := signature_model sig norm dim
  obtain ⟨j⟩ := (basisModel H b).kernel_equiv
    ((standardModel B I d).transport (sig.coordinates norm dim).symm)
    (left.compare right) (right.compare left)
  refine ⟨(e.trans j).trans ?_⟩
  rw [Principal.projection_kernel,IntegralRows.kernel_eq]
  exact (change_kernel (FiniteIsometries.diagonal B d) (box).level (box).level_compact
    (sig.coordinates norm dim).symm).some.symm

include reg in
theorem faithful_signed {r : ℕ} [Fact r.Prime]
    (h : Geometry H σ r (δ) (box).level) :
    let C := AffineGroup.congruenceKernel A
    Nonempty (C ≃ₜ* (p (δ) (box).level).ker) ∧
      ∀ (j : C ≃ₜ* (p (δ) (box).level).ker)
        (t : CircleGenerator (GroupOf (δ) (box).level) (p (δ) (box).level).ker),
        Signed C r (t.sign.comp j.toMonoidHom) := by
  obtain ⟨d₀,q,_⟩ := h
  obtain ⟨e⟩ := faithful_kernel sig norm dim A reg
  refine ⟨⟨e.trans (kernelEquiv (δ) (box).level (box).level_compact)⟩,?_⟩
  intro j t
  rw [t.same_sign d₀]
  exact q.pull j

end
end ACSP.Arithmetic.Dihedral

