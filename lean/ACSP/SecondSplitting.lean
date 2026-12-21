import ACSP.AdelicLine
import ACSP.HamiltonSplitting

/-!
# Integral symplectic coordinates at almost all places

The integral splitting used for the Hamilton algebra works for any
quaternion algebra when 2 and the two parameters are units. It uses
a solution of u² − aw² = b and requires no square root of a.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D}
    {t m n ℓ : ℕ} [Fact t.Prime] [Fact m.Prime] [Fact n.Prime] [Fact ℓ.Prime]
    {L M : LocalGroups (HeightOneSpectrum (𝓞 F))}

local notation "Pl" => HeightOneSpectrum (𝓞 F)

attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation
open Module SplitUnitary Sp.Line
variable {P : LocalGroups.LocalNorms (F := F) L}


attribute [local instance] FiniteIdeles.proper
open HamiltonSplit
open scoped Quaternion
variable {v : HeightOneSpectrum (𝓞 F)} (c : Integral B v) (d : Fin 3 → Fˣ)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "σ" => algebraMap F (v.adicCompletion F)
local notation "Qᵥ" => B.localModel (algebraMap F (v.adicCompletion F))
local notation "dᵥ" => localDiagonal d (algebraMap F (v.adicCompletion F))

namespace FiniteIsometries
local notation "S" => factors B d
local notation "s" => standard B d
local notation "Q" => IsometryFactors.actions (factors B d) (standard B d)
local notation "M₀" => groups B d

theorem splittings (B : QuaternionModel F D) :
    ∀ᶠ w : Pl in cofinite, Nonempty (Integral B w) := by
  filter_upwards [FiniteQuaternions.integral_both B.a,FiniteQuaternions.integral_both B.b,
    FiniteQuaternions.integral_both (2:F)] with w a b t
  rw [map_ofNat] at t
  let f := algebraMap F (w.adicCompletion F)
  have na := (map_ne_zero f).mpr B.first_ne
  have nb := (map_ne_zero f).mpr B.second_ne
  obtain ⟨u,hu,z,hz,h⟩ := FiniteQuaternions.root_pair w a.1 b.1 a.2 b.2 t.2 na nb
  let δ := BinarySplit.equiv u z h na nb
  refine ⟨⟨δ,BinarySplit.adjoint u z,fun x => ?_⟩⟩
  have e := BinarySplit.integral_iff u z (w.adicCompletionIntegers F).toSubring h na nb
    a.1 a.2 b.2 t.2 hu hz (δ x)
  change BinarySplit.integral _ (δ.symm (δ x)) ↔ _ at e
  rwa [AlgEquiv.symm_apply_apply] at e

def goodDiagonal (d : Fin 3 → Fˣ) (v : Pl) : Prop :=
  ∀ i, (localDiagonal d (algebraMap F (v.adicCompletion F)) i).val ∈ v.adicCompletionIntegers F ∧
    (localDiagonal d (algebraMap F (v.adicCompletion F)) i).inv ∈ v.adicCompletionIntegers F

theorem good_diagonal (d : Fin 3 → Fˣ) :
    ∀ᶠ w : Pl in cofinite, goodDiagonal d w := by
  apply eventually_all.mpr
  intro i
  filter_upwards [FiniteQuaternions.integral_both (d i).val] with w hw
  exact ⟨hw.1,by
    change algebraMap F (w.adicCompletion F) (d i).inv ∈ _
    rw [← map_inv₀,← Units.val_inv_eq_inv_val] at hw
    exact hw.2⟩

private theorem chart_cont {K : Type} [NontriviallyNormedField K] [CompleteSpace K] {b e : K}
    (δ : ℍ[K,b,e] ≃ₐ[K] Two K) : Continuous δ ∧ Continuous δ.symm :=
  ⟨δ.toLinearEquiv.toContinuousLinearEquiv.continuous,
    δ.symm.toLinearEquiv.toContinuousLinearEquiv.continuous⟩

def secondChart : GroupSp (Fin 3) Kᵥ ≃ₜ* (M₀).G v :=
  LocalIsometry.splitChart Qᵥ dᵥ c.δ c.adj
    (chart_cont c.δ).1 (chart_cont c.δ).2

def secondPlace : (M₀).Place (GroupSp (Fin 3) Kᵥ) :=
  ⟨v,secondChart c d⟩

theorem second_integral (hd : goodDiagonal d v) (g : GroupSp (Fin 3) Kᵥ) :
    secondChart c d g ∈ (M₀).K v ↔ ∀ i j, g.val i j ∈ Oᵥ :=
  LocalIsometry.split_stabilizer Qᵥ dᵥ c.δ c.adj (Oᵥ).toSubring
    (IntegralCoefficients.lattice B v) hd c.order g

end FiniteIsometries

end
end ACSP.Arithmetic
