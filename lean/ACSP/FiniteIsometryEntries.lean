import ACSP.AffineIsometryGroup
import ACSP.PlaneEntries

/-! # The topology and compact open subgroups in the affine coordinates -/
namespace ACSP.Arithmetic.FiniteIsometries
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Hermitian.ScalarPoints.Equations
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] (B : QuaternionModel F D) (d : I → Fˣ)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "M" => groups B d
local notation "T" => factors B d
local notation "A" => 𝔸ᶠ[F]

open AmbientPlane.LocalActions
variable (v : HeightOneSpectrum (𝓞 F))
local notation "P" => v.adicCompletion F

def coords (g : (M).G v) (l : Vars I) : P :=
  IntegralCoefficients.homeo B v (LocalIsometry.rows (B := B.localModel (algebraMap F P))
    (d := localDiagonal d (algebraMap F P)) (oriented g l.1) l.2.1 l.2.2.1) l.2.2.2

theorem coords_eq (g : (M).G v) :
    coords B d v g = entries B.a B.b d (R := P) ((T).model v g) := by
  funext l
  obtain ⟨c,i,j,k⟩ := l
  cases c <;> fin_cases k <;> rfl

theorem coords_closed : IsClosedEmbedding (coords B d v) := by
  let C := B.localModel (algebraMap F P)
  let a := localDiagonal d (algebraMap F P)
  let read := fun x : Vars I → P => fun i j : I =>
    (IntegralCoefficients.homeo B v).symm (fun k => x (false,i,j,k))
  have cr : Continuous read := continuous_pi fun i => continuous_pi fun j =>
    (IntegralCoefficients.homeo B v).symm.continuous.comp (continuous_pi fun _ => continuous_apply _)
  have ct : Continuous (coords B d v) := by
    apply continuous_pi
    intro j
    exact (continuous_apply j.2.2.2).comp ((IntegralCoefficients.homeo B v).continuous.comp
      ((continuous_apply_apply j.2.1 j.2.2.1).comp ((LocalIsometry.closed C a).continuous.comp
        (oriented_continuous j.1))))
  apply closed_of_recovery ct cr
  have eq : read ∘ coords B d v = LocalIsometry.rows (B := C) (d := a) :=
    funext fun g => funext fun i => funext fun j => (IntegralCoefficients.homeo B v).symm_apply_apply _
  rw [eq]
  exact LocalIsometry.closed C a

theorem coords_integral :
    ∀ᶠ w in cofinite, ∀ g, g ∈ (M).K w ↔ ∀ j, coords B d w g j ∈ w.adicCompletionIntegers F := by
  filter_upwards [standard B d] with w hw
  intro g
  rw [hw]
  let rows := LocalIsometry.rows (B := B.localModel (algebraMap F (w.adicCompletion F)))
    (d := localDiagonal d (algebraMap F (w.adicCompletion F)))
  have equiv (y : (M).G w) : (T).integral w y ↔ ∀ i j k,
      IntegralCoefficients.homeo B w (rows y i j) k ∈ w.adicCompletionIntegers F := by
    refine forall_congr' fun i => forall_congr' fun j => ?_
    change rows y i j ∈ IntegralCoefficients.lattice B w ↔ _
    rw [IntegralCoefficients.preimage]
    rfl
  rw [equiv,equiv]
  constructor
  · rintro ⟨h,l⟩ ⟨b,i,j,k⟩
    cases b
    · exact h i j k
    exact l i j k
  intro h
  exact ⟨fun i j k => h (false,i,j,k),fun i j k => h (true,i,j,k)⟩

def finiteEntries : (M).H → Vars I → A :=
  (M).coordinates (R := fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletion F) (coords B d)
    (O := fun w => (w.adicCompletionIntegers F : Set (w.adicCompletion F))) (coords_integral B d)

theorem finiteEntries_closed : IsClosedEmbedding (finiteEntries B d) :=
  (M).coordinates_closed (R := fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletion F)
    (O := fun w => (w.adicCompletionIntegers F : Set (w.adicCompletion F)))
    (coords B d) (coords_integral B d) (coords_closed B d) (fun _ => Valued.isOpen_valuationSubring _)

end
end ACSP.Arithmetic.FiniteIsometries
