import ACSP.InertiaValues
import ACSP.ParityFrobenius
import ACSP.ParityApproximation

/-! # The normalized valuation on the number field fixed by inertia -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
namespace FiniteIsometries
open AmbientPlane.LocalActions

open TwoLines FiniteIdeles
namespace AtOdd
open LocalInertia
attribute [local instance] LocalInertia.closureNorm LocalInertia.ultra
local notation "Ω" => AlgebraicClosure (v.adicCompletion F)
variable (C : FiniteIdeles.Reciprocity F)


def usualInertia : Prop :=
  ∀ v : Pl, C.inertia v = (LocalInertia.inertia (v.adicCompletion F)).map (C.decomposition v)

theorem parityVal_eq {x y : (Kᵥ)ˣ} (h : ‖x.val‖ = ‖y.val‖) :
    parityVal v x = parityVal v y := by
  apply WithZero.coe_injective
  exact (WithZero.coe_unzero _).trans ((le_antisymm
    (Valued.toNormedField.norm_le_iff.mp h.le) (Valued.toNormedField.norm_le_iff.mp h.ge)).trans
      (WithZero.coe_unzero _).symm)

theorem usualInertia.unramified (h : usualInertia C) :
    UnramifiedValues C.inertia ∅ := by
  intro w _
  let E := IntermediateField.fixedField (C.inertia w)
  have chooseUnit (x : Eˣ) : ∃ a : (w.adicCompletion F)ˣ,
      ‖a.val‖ = ‖C.embed w x.val.val‖ := by
    have hy (g) (hg : g ∈ LocalInertia.inertia (w.adicCompletion F)) :
        g (C.embed w x.val.val) = C.embed w x.val.val := by
      rw [← C.decomposition_action]
      apply congrArg
      exact (IntermediateField.mem_fixedField_iff _ _).mp x.val.property _ (by
        rw [h w]
        exact ⟨g,hg,rfl⟩)
    obtain ⟨a,ha⟩ := LocalInertia.value _ hy
    have nz : a ≠ 0 := by
      intro e
      rw [e,norm_zero,eq_comm,norm_eq_zero,map_eq_zero_iff _ (C.embed w).injective] at ha
      exact x.ne_zero (Subtype.ext ha)
    exact ⟨Units.mk0 a nz,ha⟩
  choose f hf using chooseUnit
  let val : Eˣ →* Multiplicative ℤ :=
    { toFun := fun x => parityVal w (f x)
      map_one' := by
        rw [← map_one (parityVal w)]
        apply parityVal_eq
        rw [hf]
        change ‖C.embed w 1‖ = ‖(1 : w.adicCompletion F)‖
        rw [map_one,norm_one,norm_one]
      map_mul' := by
        intro x y
        rw [← map_mul]
        apply parityVal_eq
        rw [hf,Units.val_mul (f x),norm_mul,hf,hf]
        change ‖C.embed w (x.val.val*y.val.val)‖ = _
        rw [map_mul,norm_mul] }
  refine ⟨val,fun a => ?_⟩
  rw [← parityVal_local]
  apply parityVal_eq
  rw [hf]
  change ‖C.embed w (algebraMap F (AlgebraicClosure F) a.val)‖ =
    ‖algebraMap F (w.adicCompletion F) a.val‖
  rw [C.base,LocalInertia.norm_base]

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

