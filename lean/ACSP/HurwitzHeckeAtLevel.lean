import ACSP.HurwitzHeckeRestriction
import ACSP.HurwitzStrong

/-! # Noncongruence classes with the degree eigenvalues for the Hurwitz lattice -/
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

open ACSP.Hurwitz.Hecke Module
set_option maxHeartbeats 4200000
theorem strong_plane : DenseRange (δ₀) := by
  have : CharZero Q := (RingHom.charZero_iff (algebraMap ℚ Q).injective).mp inferInstance
  have neg : algebraMap ℚ ℝ (signature 0).val < 0 := real_signature.2.1
  have pos : 0 < algebraMap ℚ ℝ (signature 1).val := by
    change 0 < algebraMap ℚ ℝ 1
    simp
  exact (strong_indefinite (d := signature) (i := 0) (j := 1) hamilton_norms neg pos).dense

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {N : Subgroup H} [N.Normal]
    {R : Reduction N G} {C : CentralQuotient (ZMod p) G}
    (lift : LinearLift R C) (t : BinaryClosure) (root : t^2+t+1 = 0)
local notation "F₂" => ZMod 2

def degree_classes : Prop :=
  let E := Hecke.binary R t root
  p^3 + 1 ≤ finrank (F₂) E ∧
  ∃ M : AdelicLevel lift (δ₀) box.level (box.rest (primeAt p)),
    let _ := M.level_compact
    p^3 - 1 ≤ finrank (F₂) (E.map (M.projection.restrictionMap (M.toQuotient (F₂))))

theorem survives [Finite G] (bound : Hecke.bounds R t root p)
    (S : Splitting (ZMod p)) (cover : HoroballCover)
    (words : lift.q = liftWords cover) (red : ∀ x, (lift.r x).val = S.six x)
    (large : 2 < p) (op : Odd p) : degree_classes lift t root := by
  obtain ⟨e,ct,rev⟩ := primeAt_field p
  have odd := primeAt_odd p large
  have split := hamilton_integral (primeAt p) odd
  obtain ⟨M,_⟩ := matched_level (primeAt p) lift S cover strong_plane words red odd split.some
    e ct rev
  have := M.level_compact
  refine ⟨bound.1,M,Hecke.image_bound R t root p bound _ ?_⟩
  exact (M.projection.restriction _ _ op (M.quotient_action (F₂))).fixed

theorem degree_at_both_primes (cover : HoroballCover) :
    degree_classes (integralThree cover) _ (third_root omegaThree) ∧
    degree_classes (integralFive cover) _ (fifth_twist omegaFive) := by
  exact ⟨survives _ _ _ Hecke.prime_three residue3 cover rfl (fun _ => rfl) (by decide) (by decide),
    survives _ _ _ Hecke.prime_five residue5 cover rfl (fun _ => rfl) (by decide) (by decide)⟩

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
