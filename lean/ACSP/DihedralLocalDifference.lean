import ACSP.DihedralTraceSupport
import ACSP.DihedralAdelicRealTrace

/-! # The local image and the original action have equal trace differences -/
namespace ACSP.Arithmetic.Dihedral
open NumberField IsDedekindDomain Topology Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing TensorProduct
noncomputable section

open Hermitian.ScalarPoints.Equations AmbientPlane.LocalActions Module
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F E I : Type} [Field F] [NumberField F] [DivisionRing E] [StarRing E]
    [Algebra F E] [Fintype I] (B : QuaternionModel F E) (d : I → Fˣ)
set_option maxHeartbeats 1100000

variable {D J : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D] [Fintype J]
    [DecidableEq I] [DecidableEq J] (R : QuaternionModel ℚ D) (a : J → ℚˣ)
    (u : (J → D) →+ (I → E)) (v : (I → E) →+ (J → D))
open FiniteIsometries

open Hermitian.ScalarPoints.Equations
local notation "G" => groups B d
local notation "A" => groups R a
set_option maxHeartbeats 1400000

open Picard.Sim.Away.Local Hermitian.Trace
def traceDifference (p : HeightOneSpectrum (𝓞 F)) (g : (G).G p) :=
  realTrace (coords B d p g - coords B d p 1)

theorem difference_at (p : HeightOneSpectrum (𝓞 F)) (z : (G).H) :
    evalAt p (realTrace (finiteEntries B d z - finiteEntries B d 1)) =
      traceDifference B d p (((G).factor p).proj z) := by
  rw [realTrace,map_sum]
  rfl

theorem local_difference (M : BaseChange R B)
    (linU : ∀ a : D, ∀ z, u (a • z) = embed M a • u z)
    (linV : ∀ a : D, ∀ z, v (embed M a • z) = a • v z)
    (proj : ∀ x, u (v x) = x)
    (η : (G).H →* (A).H) (c : Vars J → 𝔸ᶠ[ℚ])
    (formula : ∀ z j, finiteEntries R a (η z) j =
      extendEntries (changeEntries B R u v) (finiteEntries B d z) j + c j)
    {t : ℕ} [Fact t.Prime] (σ : F →+* ℚ_[t])
    (y : (G).G (Auxiliary.EmbeddingPrime.place σ)) :
    let p := Auxiliary.EmbeddingPrime.place σ
    let w := p.under (𝓞 ℚ)
    let z := ((G).factor p).incl y
    liftScalar p (traceDifference R a w (((A).factor w).proj (η z))) =
      traceDifference B d p y := by
  intro p w z
  let L := changeEntries B R u v
  have diff : finiteEntries R a (η z) - finiteEntries R a 1 =
      extendEntries L (finiteEntries B d z - finiteEntries B d 1) := by
    change _ = adelicEntries L _
    rw [map_sub]
    funext j
    rw [Pi.sub_apply,← map_one η,formula,formula,add_sub_add_right_eq_sub]
    rfl
  have supp (q : HeightOneSpectrum (𝓞 F)) (ne : q ≠ p) (i : Vars I) :
      (finiteEntries B d z - finiteEntries B d 1) i q = 0 := by
    change coords B d q (((G).factor q).proj (((G).factor p).incl y)) i - coords B d q 1 i = 0
    rw [(G).disjoint ne,sub_self]
  rw [← difference_at,diff,single_real_trace M u v linU linV proj σ _ supp,difference_at]
  exact congrArg (traceDifference B d p) (((G).factor p).left y)

end
end ACSP.Arithmetic.Dihedral
