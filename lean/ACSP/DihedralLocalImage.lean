import ACSP.DihedralChartTrace
import ACSP.DihedralAdelicRoot

/-! # The local trace embedding preserves trace after subtracting the identity -/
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
set_option maxHeartbeats 600000

open Picard.Sim.Away.Local Hermitian.Trace
open Sp
variable {t : ℕ} [Fact t.Prime]
variable (x : Place B ℚ_[t]) (y : Place R ℚ_[t])
    (η : (groups B d).H →* (groups R a).H)

def localImage : GroupSp I ℚ_[t] →* GroupSp J ℚ_[t] :=
  ((factors R a).splitPlace y).factor.proj.comp
    (η.comp ((factors B d).splitPlace x).factor.incl)

theorem localImage_continuous (ct : Continuous η) : Continuous (localImage B d R a x y η) :=
  ((factors R a).splitPlace y).pr.comp (ct.comp ((factors B d).splitPlace x).inc)

theorem localImage_support
    (L : (Vars I → F) →+ (Vars J → ℚ)) (c : Vars J → 𝔸ᶠ[ℚ])
    (formula : ∀ z j, finiteEntries R a (η z) j =
      extendEntries L (finiteEntries B d z) j + c j) (g : GroupSp I ℚ_[t]) :
    η (((factors B d).splitPlace x).factor.incl g) =
      ((factors R a).splitPlace y).factor.incl (localImage B d R a x y η g) := by
  let h := η (((factors B d).splitPlace x).factor.incl g)
  have e : h = ((A).factor (x.prime.under (𝓞 ℚ))).incl
      (((A).factor (x.prime.under (𝓞 ℚ))).proj h) :=
    affine_support B d R a η L c formula x.prime ((factors B d).chart x g)
  rw [rational_under B R x y] at e
  change h = ((A).factor y.prime).incl ((factors R a).chart y
    (((factors R a).chart y).symm (((A).factor y.prime).proj h)))
  rwa [ContinuousMulEquiv.apply_symm_apply]

theorem localImage_trace (M : BaseChange R B)
    (linU : ∀ a : D, ∀ z, u (a • z) = embed M a • u z)
    (linV : ∀ a : D, ∀ z, v (embed M a • z) = a • v z)
    (proj : ∀ x, u (v x) = x)
    (c : Vars J → 𝔸ᶠ[ℚ])
    (formula : ∀ z j, finiteEntries R a (η z) j =
      extendEntries (changeEntries B R u v) (finiteEntries B d z) j + c j)
    (g : GroupSp I ℚ_[t]) :
    (localImage B d R a x y η g).val.trace - (1 : GroupSp J ℚ_[t]).val.trace =
      g.val.trace - (1 : GroupSp I ℚ_[t]).val.trace := by
  let h := (factors B d).chart x g
  let z := η (((G).factor x.prime).incl h)
  have e : liftScalar x.prime
      (traceDifference R a (x.prime.under (𝓞 ℚ)) (((A).factor (x.prime.under (𝓞 ℚ))).proj z)) =
      traceDifference B d x.prime h :=
    local_difference B d R a u v M linU linV proj η c formula x.σ h
  have src := chart_difference B d x h
  rw [show ((factors B d).chart x).symm h = g from ContinuousMulEquiv.symm_apply_apply _ _] at src
  refine (chart_difference R a y (((A).factor y.prime).proj z)).trans ?_
  rw [src,← e,← difference_at R a y.prime,← difference_at R a (x.prime.under (𝓞 ℚ)),
    compatible_fields B R x y]

end
end ACSP.Arithmetic.Dihedral
