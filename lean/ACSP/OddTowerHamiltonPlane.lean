import ACSP.OddTowerConductors
import ACSP.OddTowerGeneration
import ACSP.OddTowerSurface
import ACSP.OddTowerPlaneCounts
import ACSP.OddTowerAllPlaces
import ACSP.HamiltonPrime

/-! # The last two results of Section 4 on a Hamilton plane at an odd place

The same compact open gives both the character space and the outside
level in the tower. No condition on the valuation of the negative diagonal
coefficient is required. -/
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
variable {V : OpenSubgroup (groups B d).H}
local notation "π₀" => p (diagonal B d) V
set_option maxHeartbeats 9200000

theorem hamilton_plane (ha : B.a = -1) (hb : B.b = -1)
    (neg : σ (d 0).val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν (d 0).val)
    (h₁ : d 1 = 1) (h₂ : d 2 = 1)
    (central : TheoremB.arithmeticC F) (spectral : TheoremB.spectralInputs F)
    (transfer : OddTowerTransfer J) (cp : IsCompact (V : Set (groups B d).H))
    (v : OddPlace F) :
    ∃ (dense : DenseRange (δ₀)) (onto : Function.Surjective π₀)
      (c : Integral B v.val),
      let z := secondPlace c d
      let C := secondBall c d J v.property
      (∃ base : Sp.Parameter.Base (ringAt v) C.ψ, ∃ I : Type,
        Nonempty (Weil.Coordinates
          (V := Kernel.X (GroupOf (δ₀) V) (MonoidHom.ker π₀) (Coeff 2)) I
          ((Kernel.adelic (Coeff 2) onto (ker_inner π₀)).comp z.factor.incl)
          (base.action (0 : Fin 3)))) ∧
      ∀ (π : (FieldAt v)ˣ) (uniform : Valued.v π.val = WithZero.exp (-1 : ℤ)),
        Sp.Parameter.Depth.Formula v.val uniform (planeTower cp dense c) (Coeff 2) := by
  have : CharZero D := (RingHom.charZero_iff (algebraMap F D).injective).mp inferInstance
  have hd : B.definite := fun τ => by rw [ha,hb,map_neg,map_one]; constructor <;> norm_num
  have law := PositiveNorms.model (QuadraticForms.reduced_norm F) hd σ
  have h := plane_inputs hd law neg other h₁ h₂ central spectral
    (transfer.conductors hd law d)
  have split := exists_integral B v.val ha hb v.property
  have sur := (properties (δ₀) V cp h.dense).1
  refine ⟨h.dense,sur,split.some,?_,fun π uniform => ?_⟩
  · let C := secondBall split.some d J v.property
    have base : Sp.Parameter.Base (ringAt v) C.ψ := by
      unfold ringAt
      rw [← second_ring split.some d J v.property]
      exact C.base
    have cen := (central_second split.some (second_inside split.some d h.strong) law cp
      h.dense h.pair (h.plane v.val) (h.smaller v.val)).1
    refine ⟨base,Sp.Parameter.Depth.level_coordinates base (secondPlace split.some d).factor
      cp h.dense sur (v.val.adicCompletionIntegers F).mem_or_inv_mem
      (secondPlace split.some d).inc cen ?_⟩
    exact h.odd_rank cp h₁ h₂ hd law sur v split
  let T := planeTower cp h.dense split.some
  let C := secondBall split.some d J v.property
  have base : Sp.Parameter.Base (ringAt v) C.ψ := by
    unfold ringAt
    rw [← second_ring split.some d J v.property]
    exact C.base
  have cen := (central_second split.some (second_inside split.some d h.strong) law
    T.compact h.dense h.pair (h.plane v.val) (h.smaller v.val)).1
  apply Sp.Parameter.Depth.from_generated v.val base uniform T
    (plane_generated ha hb neg other h₁ h₂) (secondPlace split.some d).inc cen
  exact h.odd_rank T.compact h₁ h₂ hd law T.whole_onto v split

end
end ACSP.Arithmetic.FiniteIsometries
