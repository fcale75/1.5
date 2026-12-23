import ACSP.HurwitzHeckeLattice

/-! The reductions used by the cubic and the finite Weil action are trivial
on a normal open subgroup defined by conditions at two and p alone. -/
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
open Words Sp FiniteModel LevelSpace
open groupCohomology OddDivision

open ACSP.Hurwitz.Hecke Sp.Parameter.Depth
set_option maxHeartbeats 4200000

theorem small_normal (p : ℕ) [Fact p.Prime] :
    ∃ (e : ℚ_[p] ≃+* (primeAt p).adicCompletion ℚ)
      (W : OpenSubgroup (box.U (primeAt p)).toSubgroup), W.toSubgroup.Normal ∧
      ∀ g : Linear, localMap (primeAt p) g ∈ W →
        localMap (primeAt p) g ∈ closeToOne (primeAt p) e := by
  obtain ⟨e,_,ct⟩ := primeAt_field p
  have : CompactSpace (atPlace (primeAt p)).toSubgroup :=
    isCompact_iff_compactSpace.mp (compact_atPlace _)
  have : TotallyDisconnectedSpace (atPlace (primeAt p)).toSubgroup :=
    inferInstanceAs (TotallyDisconnectedSpace (box.U (primeAt p)).toSubgroup)
  obtain ⟨W,sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (close_open _ e ct) (close_one _ e)
  exact ⟨e,W.toOpenSubgroup,W.isNormal',fun _ h => sub h⟩

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {N : Subgroup H}
    {R : Reduction N G} {C : CentralQuotient (ZMod p) G}
    (lift : LinearLift R C) (t : BinaryClosure) (root : t^2+t+1 = 0)
    (cover : HoroballCover)

include lift in
theorem two_places (S : Splitting (ZMod p)) (large : 2 < p) (words : lift.q = liftWords cover)
    (red : ∀ x, (lift.r x).val = S.six x) :
    ∃ W : OpenSubgroup box.level.toSubgroup, W.toSubgroup.Normal ∧
      (∀ x, (box.localFactor (primeAt 2)).proj x = 1 →
        (box.localFactor (primeAt p)).proj x = 1 → x ∈ W) ∧
      TrivialAt (planeData cover) (N := N) t root W := by
  obtain ⟨e,A,ha,sa⟩ := small_normal 2
  obtain ⟨f,B,hb,sb⟩ := small_normal p
  let i := (box.localFactor (primeAt 2)).proj
  let j := (box.localFactor (primeAt p)).proj
  let W := OpenSubgroup.comap i (box.local_pr _) A ⊓ OpenSubgroup.comap j (box.local_pr _) B
  refine ⟨W,?_,?_,?_⟩
  · change (A.toSubgroup.comap i ⊓ B.toSubgroup.comap j).Normal
    infer_instance
  · intro x hx hy
    change i x = 1 at hx
    change j x = 1 at hy
    change i x ∈ A ∧ j x ∈ B
    rw [hx,hy]
    exact ⟨A.one_mem,B.one_mem⟩
  intro l hl
  have h₂ := sa l hl.1
  have hp := sb l hl.2
  change liftWords cover l ∈ N ∧ ResiduePencil.matrix _ _ (liftWords cover l) = 1
  rw [R.mem]
  refine ⟨⟨close_trivial _ e cover l h₂,?_⟩,close_residue _ e cover _ _ l h₂⟩
  rw [← words,lift.comm,close_odd lift S large red f l hp,map_one]

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
