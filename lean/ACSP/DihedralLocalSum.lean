import ACSP.DihedralAdelicSum
import ACSP.DihedralLocalImage

/-! # The trace embedding preserves additive relations at the split place -/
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
open Sp
variable {t : ℕ} [Fact t.Prime]


theorem localImage_sum (x : Place B ℚ_[t]) (y : Place R ℚ_[t])
    (η : (G).H →* (A).H)
    (L : (Vars I → F) →+ (Vars J → ℚ)) (c : Vars J → 𝔸ᶠ[ℚ])
    (formula : ∀ z j, finiteEntries R a (η z) j =
      extendEntries L (finiteEntries B d z) j + c j)
    (g h l m : GroupSp I ℚ_[t]) (eq : g.val + h.val = l.val + m.val) :
    let r := localImage B d R a x y η
    (r g).val + (r h).val = (r l).val + (r m).val := by
  intro r
  have e := affine_sum B d R a η L c formula _ _ _ _ ((split_sum B d x g h l m).mp eq)
  simp only [localImage_support B d R a x y η L c formula] at e
  exact (split_sum R a y _ _ _ _).mpr e

theorem localImage_injective (x : Place B ℚ_[t]) (y : Place R ℚ_[t])
    (η : (G).H →* (A).H) (inj : Function.Injective η)
    (L : (Vars I → F) →+ (Vars J → ℚ)) (c : Vars J → 𝔸ᶠ[ℚ])
    (formula : ∀ z j, finiteEntries R a (η z) j =
      extendEntries L (finiteEntries B d z) j + c j) :
    Function.Injective (localImage B d R a x y η) := by
  intro g h e
  let v := ((factors B d).splitPlace x).factor
  have a₁ : η (v.incl g) = η (v.incl h) := by
    rw [localImage_support B d R a x y η L c formula,localImage_support B d R a x y η L c formula,e]
  exact (v.left g).symm.trans ((congrArg v.proj (inj a₁)).trans (v.left h))

end
end ACSP.Arithmetic.Dihedral
