import ACSP.DihedralRowsAdd
import ACSP.DihedralChartTrace

/-! # Additive relations in the coordinates of a split factor -/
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


theorem coefficient_add (p : HeightOneSpectrum (𝓞 F)) (u v : B.completed p) :
    IntegralCoefficients.homeo B p (u + v) =
      IntegralCoefficients.homeo B p u + IntegralCoefficients.homeo B p v := by
  funext k
  fin_cases k <;> rfl

variable (x : Place B ℚ_[t])
local notation "b₀" => Pi.basisFun (B.completed x.prime) I
local notation "T" => x.completedRows d

theorem chart_entry (g : GroupSp I ℚ_[t]) (s : Bool) (i j : I) (k : Fin 4) :
    coords B d x.prime ((factors B d).chart x g) (s,i,j,k) =
      IntegralCoefficients.homeo B x.prime (((T).action (oriented g s)).val (b₀ i) j) k := by
  cases s <;> rfl

theorem chart_sum (g h l m : GroupSp I ℚ_[t]) :
    g.val + h.val = l.val + m.val ↔
    coords B d x.prime ((factors B d).chart x g) + coords B d x.prime ((factors B d).chart x h) =
      coords B d x.prime ((factors B d).chart x l) + coords B d x.prime ((factors B d).chart x m) := by
  constructor
  · intro eq
    funext z
    obtain ⟨s,i,j,k⟩ := z
    have e : (oriented g s).val + (oriented h s).val =
        (oriented l s).val + (oriented m s).val := by
      cases s
      · exact eq
      exact inverse_sum _ _ _ _ eq
    have b := congrFun (((T).action_sum _ _ _ _).mp e (b₀ i)) j
    have r := congrArg (IntegralCoefficients.homeo B x.prime) b
    simp only [Pi.add_apply,coefficient_add] at r
    simp only [Pi.add_apply,chart_entry]
    exact congrFun r k
  intro eq
  apply ((T).action_sum _ _ _ _).mpr
  have e : (T).lift g + (T).lift h = (T).lift l + (T).lift m := by
    apply (b₀).ext
    intro i
    funext j
    apply (IntegralCoefficients.homeo B x.prime).injective
    simp only [LinearMap.add_apply, Pi.add_apply, coefficient_add]
    funext k
    have r := congrFun eq (false,i,j,k)
    simp only [Pi.add_apply,chart_entry] at r
    exact r
  exact fun v => LinearMap.congr_fun e v

end
end ACSP.Arithmetic.Dihedral
