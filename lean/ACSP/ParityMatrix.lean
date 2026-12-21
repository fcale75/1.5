import ACSP.ParityConjugation

/-! # The change of variables at almost every odd place -/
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

private theorem turn_integral {K : Type} [Field K] (O : Subring K) (a : Kˣ)
    (ha : a.val ∈ O) (hb : a.inv ∈ O) : integralGL O (turn a) := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    first | exact ha | exact hb | exact O.zero_mem | exact O.neg_mem O.one_mem

variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ)

theorem twistMatrix_integral (β : Dˣ) :
    ∀ᶠ v : Pl in cofinite, ∀ c : Integral B v,
      integralGL (v.adicCompletionIntegers F).toSubring (twistMatrix J c d β) := by
  filter_upwards [good_diagonal d,integral_rational B β.val,integral_rational B β.inv]
    with w diag f g c
  let O := (w.adicCompletionIntegers F).toSubring
  let a := localDiagonal d (algebraMap F (w.adicCompletion F)) 2
  let m := Units.mapEquiv c.δ.toRingEquiv.toMulEquiv (J.model w (J.rational w β))
  have h : integralGL O m := by
    unfold m
    rw [J.rational_apply]
    exact ⟨(c.order _).mp f,(c.order _).mp g⟩
  have t := integralGL.iff_units.mp (turn_integral O a (diag 2).1 (diag 2).2)
  let U := (integralRing O).toSubmonoid.units
  exact integralGL.iff_units.mpr (U.mul_mem (U.mul_mem t (integralGL.iff_units.mp h)) (U.inv_mem t))

variable (c : Integral B v) (odd : (2 : 𝓞 F) ∉ v.asIdeal)

def ballConjugation (β : Dˣ)
    (h : integralGL (Oᵥ).toSubring (twistMatrix J c d β)) :
    Balls.Conjugation (secondBall c d J odd) (twistBy J β) where
  B := twistMatrix J c d β
  p := conjugateSL (twistMatrix J c d β)
  comm g := by
    unfold secondBall
    rw [(local_ball c d J odd).choose_spec.2.1]
    exact twistBy_second J c d β g
  conj := conjugateSL_matrix _
  integral i j := by rw [second_ring]; exact h.1 _ _
  inv := by
    rw [second_ring]
    have hi := h.det.2
    rw [Units.inv_eq_val_inv,Units.val_inv_eq_inv_val,GeneralLinearGroup.val_det_apply] at hi
    exact hi

theorem ball_radicand (β : Dˣ) (f : ℕ)
    (h : integralGL (Oᵥ).toSubring (twistMatrix J c d β)) :
    algebraMap F Kᵥ (radicand B f β).val =
      -(ballConjugation J d c odd β h).multiplier f := by
  change algebraMap F Kᵥ (-2^f * B.nrd β.val) =
    -(((2^f : ℕ) : Kᵥ) * (twistMatrix J c d β).val.det)
  rw [map_mul,map_neg,map_pow,map_ofNat,neg_mul,twistMatrix_det,Nat.cast_pow,Nat.cast_ofNat]

theorem ball_integers (x : Kᵥ) :
    x ∈ (secondBall c d J odd).d.O ↔ ‖x‖ ≤ 1 := by
  rw [second_ring,Valued.toNormedField.norm_le_one_iff]
  rfl

end FiniteIsometries
end
end ACSP.Arithmetic

