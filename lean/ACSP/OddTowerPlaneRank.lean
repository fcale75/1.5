import ACSP.HurwitzCentralAxes
import ACSP.OddTowerAxes

/-! # Rank at a prescribed odd split place of a totally real field -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {F D : Type} [Field F] [NumberField F] [IsTotallyReal F] [DivisionRing D] [StarRing D] [Algebra F D] [CharZero D]
    {B : QuaternionModel F D} {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L}
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
namespace FiniteIsometries
open AmbientPlane.LocalActions ClassSet
variable {d : Fin 3 → Fˣ} {V : OpenSubgroup (groups B d).H} {A : AuxiliaryPrimes B 2}
    {J : LocalAlgebras B P}
local notation "Q₀" => IsometryFactors.actions (factors B d) (standard B d)
local notation "G₀" => groups B d
local notation "π₀" => p (diagonal B d) V


set_option maxHeartbeats 6800000 in
theorem SplitDefinite.rank_at_odd_place (data : SplitDefinite d J)
    (strong : (Q₀).SplitStrong) (surf : (Q₀).Surfaces)
    (plane : ∀ w, CentralAway (diagonal B d) w)
    (smaller : ∀ w, CentralInSubgroup (diagonal B d) (B.stabilizer d) w)
    (pair : DenseRange (diagonal B (firstTwo d)))
    (cp : IsCompact (V : Set (G₀).H)) (dense : DenseRange (diagonal B d))
    (h₁ : d 1 = 1) (h₂ : d 2 = 1) (hd : B.definite) (norm : B.NormTheorem)
    (onto : Function.Surjective π₀)
    {q : ℕ} [Fact q.Prime] (v : HeightOneSpectrum (𝓞 F))
    (above : (q : 𝓞 F) ∈ v.asIdeal) (odd : (2 : 𝓞 F) ∉ v.asIdeal)
    (split : Nonempty (Integral B v)) (good : goodDiagonal d v) :
    ∀ (x : Kernel.X (GroupOf (diagonal B d) V) (MonoidHom.ker π₀) (Coeff 2))
      (W : Shear.Mat (v.adicCompletion F)), W.IsSymm →
      Sp.freq (secondBall split.some d J odd).d.add
        ((Kernel.adelic (Coeff 2) onto (ker_inner π₀)).comp
          (secondPlace split.some d).factor.incl) W x → W.rank ≤ 1 := by
  obtain ⟨A,hq,h,axes,eq⟩ := data.central_axes hd norm strong surf plane smaller cp dense pair q
  have mem : v ∈ eligible d A := by
    refine ⟨odd,split,good,?_,?_,?_⟩
    · exact (EmbeddingPrime.away A.w.σ above (hq.trans A.tm).ne').symm
    · exact (EmbeddingPrime.away A.x.σ above ((hq.trans A.tm).trans A.mn).ne').symm
    rintro ⟨i,hi⟩
    exact EmbeddingPrime.away (A.v i).σ above hq.ne' hi
  let r : eligible d A := ⟨v,mem⟩
  intro x W sym freq
  refine axes.rank_prescribed cp dense h₁ h₂ (B.sum_norms hd norm) onto r x W sym ?_
  rw [eq r]
  exact freq

end FiniteIsometries
end
end ACSP.Arithmetic

