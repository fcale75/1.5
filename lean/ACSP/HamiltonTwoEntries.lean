import ACSP.IntegralTestTwo
import ACSP.HamiltonRationalAction
import ACSP.CompactLevel

/-!
# Scalar coordinates for the difference from the identity

Use the chosen rational basis in the source. Read each output
quaternion by its four coefficients in F.
-/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton Module Topology
open NumberField IsDedekindDomain Filter Inversion.Integrality
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

variable {F D I J : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (B : QuaternionModel F D) (b : Basis J ℚ F) (d : I → Fˣ)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "L" => FiniteIsometries.groups B d
local notation "δ" => FiniteIsometries.diagonal B d
local notation "Mat" => Matrix (I × J) (I × J) Rational
local notation "G" => Form.group (hermitian d B)

abbrev Positions (I J : Type) := (I × J) × I × Fin 4

def difference (g : G) (i : Positions I J) : F :=
  B.vector.symm (g.val (axis b i.1) i.2.1 - axis b i.1 i.2.1) i.2.2

def rebuild : (Positions I J → F) →+ Mat where
  toFun t := Matrix.of fun p q =>
    star (component B (b.coord p.2) (B.vector (fun l => t (q,p.1,l))))
  map_zero' := by
    ext p q : 1
    change star (component B (b.coord p.2) (B.vector 0)) = 0
    rw [map_zero,map_zero,star_zero]
  map_add' x y := by
    ext p q : 1
    change star (component B (b.coord p.2) (B.vector
      ((fun l => x (q,p.1,l)) + (fun l => y (q,p.1,l))))) = _
    rw [map_add,map_add,star_add]
    rfl

theorem rebuild_difference (ha : B.a = -1) (hb : B.b = -1) (g : G) :
    rebuild (I := I) B b (difference B b d g) = Hamilton.action b ha hb d g - 1 := by
  rw [← map_one (Hamilton.action b ha hb d)]
  ext p q : 1
  change star (component B (b.coord p.2) (B.vector (B.vector.symm
    (g.val (axis b q) p.1 - axis b q p.1)))) = _
  rw [LinearEquiv.apply_symm_apply,map_sub,star_sub]
  rfl

variable (v : HeightOneSpectrum (𝓞 F))
local notation "Dᵥ" => completed B v
local notation "σ" => algebraMap F (HeightOneSpectrum.adicCompletion F v)
local notation "T" => FiniteIsometries.factors B d

def localDifference (g : (L).G v) (i : Positions I J) : v.adicCompletion F :=
  let x := (B.toLocal σ) ∘ (axis b i.1 : I → D)
  IntegralCoefficients.homeo B v (((T).model v g).val x i.2.1 - x i.2.1) i.2.2

set_option maxHeartbeats 800000 in
omit [Fintype J] [DecidableEq J] in
theorem local_difference (g : G) (i : Positions I J) :
    localDifference B b d v ((δ) g v) i = (σ) (difference B b d g i) := by
  unfold localDifference
  change IntegralCoefficients.homeo B v
    (((T).model v ((T).loc v g)).val ((B.toLocal σ) ∘ axis b i.1) i.2.1 -
      (B.toLocal σ) (axis b i.1 i.2.1)) i.2.2 = _
  rw [(T).loc_apply,localGroup,extendGroup_point]
  simp only [Function.comp_apply,← map_sub]
  obtain ⟨q,p,l⟩ := i
  fin_cases l <;> rfl

end
end ACSP.Arithmetic.HamiltonSplit
