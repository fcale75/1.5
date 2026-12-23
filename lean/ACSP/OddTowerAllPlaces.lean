import ACSP.OddTowerSingleAxis
import ACSP.OddTowerSurface

/-! # All characters have rank at most one at every odd split place -/
namespace ACSP.Arithmetic.FiniteIsometries
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain HeightOneSpectrum
open Topology Filter OddDivision
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [IsTotallyReal F] [DivisionRing D]
    [StarRing D] [Algebra F D] {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {σ : F →+* ℝ} {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
local notation "Q₀" => IsometryFactors.actions (factors B d) (standard B d)
local notation "δ₀" => diagonal B d

open HamiltonSplit Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
variable [CharZero D] {V : OpenSubgroup (groups B d).H}
local notation "π₀" => p (diagonal B d) V

set_option maxHeartbeats 7000000 in
theorem PlaneInputs.odd_rank (h : PlaneInputs d J)
    (cp : IsCompact (V : Set (groups B d).H)) (h₁ : d 1 = 1) (h₂ : d 2 = 1)
    (hd : B.definite) (norm : B.NormTheorem) (onto : Function.Surjective π₀)
    (v : OddPlace F) (split : Nonempty (Integral B v.val)) :
    ∀ (x : Kernel.X (GroupOf (diagonal B d) V) (MonoidHom.ker π₀) (Coeff 2))
      (W : Shear.Mat (FieldAt v)), W.IsSymm →
      Sp.freq (secondBall split.some d J v.property).d.add
        ((Kernel.adelic (Coeff 2) onto (ker_inner π₀)).comp
          (secondPlace split.some d).factor.incl) W x → W.rank ≤ 1 := by
  obtain ⟨A,u,axes,eq⟩ := h.data.one_axis hd norm h.strong h.surf h.plane h.smaller cp
    h.dense h.pair v split
  intro x W sym freq
  refine axes.rank_prescribed cp h.dense h₁ h₂ (B.sum_norms hd norm) onto () x W sym ?_
  rw [eq]
  exact freq

end
end ACSP.Arithmetic.FiniteIsometries
