import ACSP.HurwitzHeckeNeighborhood
import ACSP.HurwitzHeckeBox
import ACSP.HurwitzHeckeCosets

/-! # Hecke operators at every place away from two and the level prime

Choose b rational in the given local double coset and sufficiently close
to the identity at two and p. The second map is conjugation by b modulo
signs. The transfer below is on the level subgroup N itself. -/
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

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {N : Subgroup H}
    {R : Reduction N G} {C : CentralQuotient (ZMod p) G}
    (lift : LinearLift R C) (t : BinaryClosure) (root : t^2+t+1 = 0)
    (cover : HoroballCover)

def all_local (R : Reduction N G) (p : ℕ) [Fact p.Prime] (cover : HoroballCover) :
    Prop :=
  let D := planeData cover
  ∀ (q : HeightOneSpectrum (𝓞 ℚ)), primeAt 2 ≠ q → primeAt p ≠ q →
    ∀ a : (L₀).G q, ∃ (b : G₀) (W : OpenSubgroup box.level.toSubgroup),
      TrivialAt D (N := N) t root W ∧
      (∃ u : box.level.toSubgroup, u ∈ W ∧ (δ₀) b = u.val * ((L₀).factor q).incl a) ∧
      let U := D.domain b
      let d := (overlap (box.U q) a).toSubgroup.index
      U.FiniteIndex ∧ U.index = d ∧ (U.subgroupOf N).index = d ∧
      (∃ s : Reps U, ∀ x, s.r x ∈ N) ∧
      ∃ (φ : U →* H) (ok : Compatible R t root U φ),
        (∀ l, φ (D.proj b l) = D.project (D.carry b l)) ∧
        ∀ (s : Reps U) (inside : ∀ x, s.r x ∈ N)
          [Fintype (N ⧸ U.subgroupOf N)] (χ : Hecke.binary R t root) (n : N),
          (∑ x : N ⧸ U.subgroupOf N,
            χ.val (.ofMul (restrictConj R t root φ ok (levelStep s inside n x)))) =
            d • χ.val (.ofMul n)

include lift in
theorem local_operators (S : Splitting (ZMod p)) (large : 2 < p) (words : lift.q = liftWords cover)
    (red : ∀ x, (lift.r x).val = S.six x) : all_local t root R p cover := by
  obtain ⟨W,hn,sub,kill⟩ := two_places lift t root cover S large words red
  let D := planeData cover
  intro q hi hj a
  have away := box.single_away q a hi hj W sub
  obtain ⟨b,e,fin,degree,ex,φ,hφ,ok⟩ := match_local (planeData cover) R t root strong_plane away kill
  rw [box.single_degree] at degree
  obtain ⟨r,hr⟩ := ex
  refine ⟨b,W,kill,e,fin,degree,?_,⟨r,hr⟩,φ,ok,hφ,?_⟩
  · exact (Nat.card_congr (levelEquiv r hr)).trans degree
  intro s inside ft χ n
  let : Fintype (H ⧸ D.domain b) := Fintype.ofEquiv _ (levelEquiv s inside)
  exact (level_transfer R t root s inside φ ok (f := fun x => χ.val (.ofMul x))
    χ.property n).trans (congrArg (fun d : ℕ => d • χ.val (.ofMul n)) degree)

theorem bounds_and_local_operators (cover : HoroballCover) :
    (degree_classes (integralThree cover) _ (third_root omegaThree) ∧
      all_local _ (third_root omegaThree) canonicalThree 3 cover) ∧
    (degree_classes (integralFive cover) _ (fifth_twist omegaFive) ∧
      all_local _ (fifth_twist omegaFive) canonicalFive 5 cover) := by
  obtain ⟨a,b⟩ := degree_at_both_primes cover
  exact ⟨⟨a,local_operators (integralThree cover) _ _ cover residue3 (by decide) rfl (fun _ => rfl)⟩,
    ⟨b,local_operators (integralFive cover) _ _ cover residue5 (by decide) rfl (fun _ => rfl)⟩⟩

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
