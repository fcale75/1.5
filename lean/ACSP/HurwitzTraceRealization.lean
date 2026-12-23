import ACSP.HurwitzTraceConjugacy
import ACSP.HurwitzTwistedPlace
import ACSP.HurwitzAdelicRealization

/-! # It suffices to match traces on every integral Hurwitz isometry

The two finite representations need not agree in the initial basis.
Trace equality makes them conjugate by a similitude. Lifting its scalar
and symplectic parts adjusts the local chart and preserves the comparison.
-/
namespace ACSP.Hurwitz.Arithmetic.LocalOrder
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain HeightOneSpectrum
open ACSP.Arithmetic Topology Filter
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable (v : HeightOneSpectrum (𝓞 ℚ))
local notation "Kᵥ" => v.adicCompletion ℚ
local notation "Oᵥ" => v.adicCompletionIntegers ℚ
local notation "Dᵥ" => hamilton.completed v
local notation "ι" => scalarMap v
open FiniteIsometries
local notation "F₀" => factors hamilton signature
local notation "L₀" => groups hamilton signature
local notation "δ₀" => diagonal hamilton signature
local notation "G₀" => Form.group (hamilton.hermitian signature)
open Words Levels
local notation "D₀" => Levels.atLevel (diagonal hamilton signature) box.level.toSubgroup
open ACSP.Hurwitz.Integral Sp FiniteModel LevelSpace
variable {p : ℕ} [Fact p.Prime] (i : (L₀).Place (GroupSp (Fin 3) ℚ_[p]))
    (h : StandardAt box i)
variable {G : Type} [Group G] {N : Subgroup H}
    {R : Reduction N G} {C : CentralQuotient (ZMod p) G} (lift : LinearLift R C)

theorem correct_reduction (trace : ∀ x, (lift.r x).val.trace = (oddReduction i h x).val.trace) :
    ∃ (u : ℤ_[p]ˣ) (b : CompactSp p),
      oddReduction (twisted i u b) (twisted_standard i u b h) = lift.r := by
  have onto : Function.Surjective lift.r := by
    intro g
    obtain ⟨x,hx⟩ := lift.joint_onto (1,g)
    exact ⟨x,congrArg Prod.snd hx⟩
  obtain ⟨a,c,hc⟩ := SymplecticTrace.conjugacy onto trace (.inl 0)
  obtain ⟨u,hu⟩ := multiplier_lift c
  obtain ⟨b,hb⟩ := symplectic_lift p a
  have eu : fUnit u = c := Units.ext hu
  refine ⟨u,b,?_⟩
  apply MonoidHom.ext
  intro g
  have t := twisted_coordinates i u b h (integralMap g)
  rw [eu,hb] at t
  apply (Sp.Parameter.change c).injective
  apply mul_left_cancel (a := a)
  apply mul_right_cancel (b := a⁻¹)
  exact t.symm.trans (hc g)

set_option maxHeartbeats 1600000 in
theorem realize_trace {K : Type} [Field K] {e : ℚ_[p] ≃+* K}
    {j : GroupSp (Fin 3) K →* (L₀).H}
    (charts : RankTransfer.Compatible e i.factor.incl j)
    (cover : HoroballCover) (dense : DenseRange (δ₀))
    (odd : (2 : 𝓞 ℚ) ∉ i.v.asIdeal)
    (words : lift.q = liftWords cover)
    (trace : ∀ x, (lift.r x).val.trace = (oddReduction i h x).val.trace) :
    ∃ M : AdelicLevel lift (δ₀) box.level (box.rest i.v),
      RankTransfer.Compatible e M.place.incl j := by
  obtain ⟨u,b,red⟩ := correct_reduction i h lift trace
  obtain ⟨M,inc⟩ := realize (twisted i u b) (twisted_standard i u b h) lift cover dense odd words red
  refine ⟨M,?_⟩
  rw [inc]
  exact twisted_compatible i u b charts

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
