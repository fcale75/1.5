import ACSP.DihedralChartSum
import ACSP.DihedralAdelicRoot

/-! # Additive relations for a single factor of the finite adeles -/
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


theorem single_sum (p : HeightOneSpectrum (𝓞 F)) (g h l m : (G).G p) :
    coords B d p g + coords B d p h = coords B d p l + coords B d p m ↔
    finiteEntries B d (((G).factor p).incl g) + finiteEntries B d (((G).factor p).incl h) =
      finiteEntries B d (((G).factor p).incl l) + finiteEntries B d (((G).factor p).incl m) := by
  let z := fun (g : (G).G p) (q : HeightOneSpectrum (𝓞 F)) =>
    coords B d q (((G).factor q).proj (((G).factor p).incl g))
  have atp (g : (G).G p) : z g p = coords B d p g :=
    congrArg (coords B d p) (((G).factor p).left g)
  constructor
  · intro e
    funext i
    apply FiniteAdeleRing.ext
    intro q
    change z g q i + z h q i = z l q i + z m q i
    by_cases eq : q = p
    · subst q
      rw [atp,atp,atp,atp]
      exact congrFun e i
    simp only [z,(G).disjoint eq]
  intro e
  funext i
  have r := congrArg (evalAt p) (congrFun e i)
  change z g p i + z h p i = z l p i + z m p i at r
  rw [atp,atp,atp,atp] at r
  exact r

theorem split_sum (x : Place B ℚ_[t]) (g h l m : GroupSp I ℚ_[t]) :
    g.val + h.val = l.val + m.val ↔
    let j := ((factors B d).splitPlace x).factor.incl
    finiteEntries B d (j g) + finiteEntries B d (j h) =
      finiteEntries B d (j l) + finiteEntries B d (j m) :=
  (chart_sum B d x g h l m).trans (single_sum B d x.prime _ _ _ _)

theorem affine_sum (η : (G).H →* (A).H)
    (L : (Vars I → F) →+ (Vars J → ℚ)) (c : Vars J → 𝔸ᶠ[ℚ])
    (formula : ∀ z j, finiteEntries R a (η z) j =
      extendEntries L (finiteEntries B d z) j + c j)
    (g h l m : (G).H)
    (eq : finiteEntries B d g + finiteEntries B d h = finiteEntries B d l + finiteEntries B d m) :
    finiteEntries R a (η g) + finiteEntries R a (η h) =
      finiteEntries R a (η l) + finiteEntries R a (η m) := by
  have s (w) : finiteEntries R a (η w) = adelicEntries L (finiteEntries B d w) + c :=
    funext (formula w)
  rw [s,s,s,s,add_add_add_comm,← map_add,eq,map_add,add_add_add_comm]

end
end ACSP.Arithmetic.Dihedral
