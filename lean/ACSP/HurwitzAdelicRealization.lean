import ACSP.HurwitzCubicAway

/-! # The integral adelic model from the reduction in one odd symplectic chart -/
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

def oddReduction : Linear →* GroupSp (Fin 3) (ZMod p) :=
  (reduce p).comp ((MonoidHom.fst _ _).comp
    ((coordinates box i h).toMulEquiv.toMonoidHom.comp integralMap))

theorem oddReduction_value (g : Linear) :
    oddReduction i h g = reduce p (coordinates box i h (integralMap g)).1 := rfl

theorem oddReduction_at (g : Linear) (a : CompactSp p)
    (eq : i.chart (embed p a) = (F₀).loc i.v (toPlane g)) :
    oddReduction i h g = reduce p a := by
  rw [oddReduction_value]
  exact congrArg (reduce p) (injective_embed p (i.chart.injective
    ((coordinates_first box i h (integralMap g)).trans eq.symm)))

variable {G : Type} [Group G] {N : Subgroup H}
    {R : Reduction N G} {C : CentralQuotient (ZMod p) G} (lift : LinearLift R C)

theorem realize (cover : HoroballCover) (dense : DenseRange (δ₀))
    (odd : (2 : 𝓞 ℚ) ∉ i.v.asIdeal)
    (words : lift.q = liftWords cover) (red : oddReduction i h = lift.r) :
    ∃ M : AdelicLevel lift (δ₀) box.level (box.rest i.v),
      M.place.incl = i.factor.incl := by
  obtain ⟨χ,ct,eq⟩ := cubic_away i h cover dense odd
  refine ⟨{
    dense := dense
    cp := box.level_compact
    integral := integralEquiv
    pair := coordinates box i h
    place := i.factor
    cont := i.inc
    pure := coordinates_pure box i h
    δ := χ
    ct := ct
    residues := ?_ },rfl⟩
  intro g
  refine Prod.ext ?_ (DFunLike.congr_fun red g)
  change χ (coordinates box i h (integralMap g)).2 = cubic (lift.q g)
  rw [words,eq]

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
