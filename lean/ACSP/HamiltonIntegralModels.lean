import ACSP.ModelAbelianization
import ACSP.QuaternionicIntegralModel
import ACSP.HamiltonConclusion

/-! # Infinitude in Theorem A for integral matrix models

Recover the kernel defined by reductions modulo positive integers
from the conclusion at compact open levels. Retain the original
rational group even when an orthogonal basis was used in the proof. -/
namespace ACSP.Arithmetic.Principal
noncomputable section
variable {G Γ R T : Type} [Group G] [Group R] [Group Γ] [DecidableEq T]
    {i : Γ →* G} {A : Γ →* Module.End ℤ (T → ℤ)}

def IntegralModel.transport (X : IntegralModel i A) (α : R ≃* G) :
    IntegralModel (α.symm.toMonoidHom.comp i) A where
  injective := α.symm.injective.comp X.injective
  coords := fun g => X.coords (α g)
  agree := by
    intro x
    change X.coords (α (α.symm (i x))) = _
    rw [α.apply_symm_apply,X.agree]
  integral := by
    intro g h
    obtain ⟨y,hy⟩ := X.integral (α g) h
    exact ⟨y,(congrArg α.symm hy).trans (α.symm_apply_apply g)⟩

end
end ACSP.Arithmetic.Principal

namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Module NumberField IsDedekindDomain Kernel IntegralRows
open scoped Classical
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] {B : QuaternionModel F D} {d : I → Fˣ}
    [CharZero D] {R : Type} [Group R] {k : Type} [Field k] [CharP k 2]
    {S : Choices B d} {i : I}
local notation "δ" => FiniteIsometries.diagonal B d

theorem Conclusion.integral_models (α : R ≃* (B.hermitian d).group)
    (h : Conclusion S i ((δ).comp α.toMonoidHom) k) :
    Principal.ModelInfinite ((standardModel B I d).transport α) := by
  apply (Principal.model_infinite_iff _).mpr
  rw [Principal.projection_kernel,IntegralRows.kernel_eq]
  let U := standardBox B I d
  obtain ⟨_,_,all⟩ := h
  have := (all U.level U.level_compact).1
  let a := abEquiv (change_kernel δ U.level U.level_compact α).some
  exact Infinite.of_injective a a.injective

end
end ACSP.Arithmetic.HamiltonSplit
