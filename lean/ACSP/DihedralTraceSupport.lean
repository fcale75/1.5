import ACSP.DihedralTraceAdeles
import ACSP.DihedralFunctionalSupport

/-! # Restriction of the trace embedding to one local factor -/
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

theorem affine_support (η : (G).H →* (A).H)
    (T : (Vars I → F) →+ (Vars J → ℚ)) (c : Vars J → 𝔸ᶠ[ℚ])
    (formula : ∀ z j, finiteEntries R a (η z) j =
      extendEntries T (finiteEntries B d z) j + c j)
    (p : HeightOneSpectrum (𝓞 F)) (y : (G).G p) :
    let w := p.under (𝓞 ℚ)
    let h := η (((G).factor p).incl y)
    h = ((A).factor w).incl (((A).factor w).proj h) := by
  intro w h
  apply RestrictedProduct.ext
  intro q
  change ((A).factor q).proj h = ((A).factor q).proj (((A).factor w).incl _)
  by_cases eq : q = w
  · subst q
    rw [((A).factor w).left]
  rw [(A).disjoint eq]
  apply (coords_closed R a q).injective
  funext j
  change finiteEntries R a (η (((G).factor p).incl y)) j q = finiteEntries R a 1 j q
  rw [← map_one η,formula,formula]
  change extendEntries T (finiteEntries B d (((G).factor p).incl y)) j q + c j q =
    extendEntries T (finiteEntries B d 1) j q + c j q
  apply congrArg (· + c j q)
  apply extendEntries_local
  intro r hr i
  have ne : r ≠ p := by rintro rfl; exact eq hr.symm
  change coords B d r (((G).factor r).proj (((G).factor p).incl y)) i = coords B d r 1 i
  rw [(G).disjoint ne]

end
end ACSP.Arithmetic.Dihedral
