import ACSP.ApproximateSteps
import ACSP.FiniteIsometries

/-! # Density of the rational isometry group at any one finite place -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open scoped NumberField.AdeleRing Quaternion
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Fintype I] [DecidableEq I] {B : QuaternionModel F D} {d : I → Fˣ}
    {M : LocalGroups (HeightOneSpectrum (𝓞 F))}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
namespace IsometryFactors
variable (T : IsometryFactors B d M) (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "A" => B.completed v
local notation "σ" => algebraMap F (v.adicCompletion F)
local notation "C" => B.localModel (σ)
local notation "H" => completedForm B d v

theorem algebra_dense :
    DenseRange (fun x : D => (B.toLocal (σ) x : B.completed v)) := by
  let f : Fin 4 → F → K := fun _ => algebraMap F K
  have h : DenseRange (Pi.map f) := DenseRange.piMap (f := f) (fun _ => v.denseRange_algebraMap F)
  apply DenseRange.of_comp (g := B.vector)
  rw [show B.toLocal (σ) ∘ B.vector = (C).vector ∘ Pi.map f from funext (B.local_vector _)]
  exact (C).vector.surjective.denseRange.comp h
    (IntegralCoefficients.homeo B v).symm.continuous

omit [DecidableEq I] in
theorem form_continuous :
    Continuous (fun p : (I → A) × (I → A) => (H).h p.1 p.2) := by
  apply continuous_finsetSum
  intro i _
  exact (((continuous_apply i).comp continuous_fst).mul continuous_const).mul
    ((continuous_apply i).comp continuous_snd).star

variable [CharZero D]

set_option maxHeartbeats 800000 in
theorem loc_dense : DenseRange (fun g : (B.hermitian d).group => (T.loc v g : M.G v)) := by
  let R := (T.loc v).range.topologicalClosure
  let S := R.comap (T.model v).symm.toMonoidHom
  have step : HasSteps S := by
    intro w a c e
    change (T.model v).symm e.element ∈ closure (Set.range (T.loc v))
    rw [(T.topology v).closure_eq_preimage_closure_image,Set.mem_preimage]
    simp only [MulEquiv.apply_symm_apply,← Set.range_comp,Function.comp_def,T.loc_apply]
    exact approximate_step (B.toLocal (σ)) (B.local_star (σ)) (B.local_form d (σ))
      (algebra_dense v) (form_continuous v) e
  have : CharZero (A) := (RingHom.charZero_iff (algebraMap K A).injective).mp inferInstance
  intro y
  have hy : T.model v y ∈ S := by rw [step.full]; trivial
  change (T.model v).symm (T.model v y) ∈ R at hy
  rw [MulEquiv.symm_apply_apply] at hy
  exact hy

end IsometryFactors
end
end ACSP.Arithmetic
