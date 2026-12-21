import ACSP.FiniteIsometries
import ACSP.ClosureCoordinates
import ACSP.RestrictedCoordinates

/-!
# The entries of a local isometry and of its inverse

The topology is the one induced by the four scalar coefficients
of each entry. Including the inverse makes the integral condition
identical to that used to define the restricted product.
-/
namespace ACSP.Arithmetic.AmbientPlane.LocalActions
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open scoped NumberField.AdeleRing Quaternion
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} {M : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {Y : AmbientPlane B d M} (Q : Y.LocalActions)
local notation "Pl" => HeightOneSpectrum (𝓞 F)

abbrev Entry := Bool × Fin 3 × Fin 3 × Fin 4

def oriented {G : Type} [Group G] (g : G) (b : Bool) : G := if b then g⁻¹ else g

theorem oriented_continuous {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (b : Bool) : Continuous fun g : G => oriented g b := by
  cases b
  · exact continuous_id
  exact continuous_inv

variable (v : HeightOneSpectrum (𝓞 F))
local notation "Dᵥ" => B.completed v
local notation "P" => v.adicCompletion F

def rows (g : M.G v) (i : Fin 3) : Fin 3 → Dᵥ :=
  (Q.model v g).val (Pi.basisFun Dᵥ (Fin 3) i)

theorem rows_closed : IsClosedEmbedding (Q.rows v) := by
  let C := B.localModel (algebraMap F (v.adicCompletion F))
  let a := localDiagonal d (algebraMap F (v.adicCompletion F))
  let e := (Q.model v).trans (LocalIsometry.model C a).symm
  have emb : IsEmbedding e := by
    refine ⟨?_,e.injective⟩
    have ct : Continuous e := (LocalIsometry.inducing C a).continuous_iff.mpr
      (Q.topology v).continuous
    exact IsInducing.of_comp ct (LocalIsometry.inducing C a).continuous (Q.topology v)
  exact (LocalIsometry.closed C a).comp (emb.toHomeomorphOfSurjective e.surjective).isClosedEmbedding

def entries (g : M.G v) (j : Entry) : P :=
  IntegralCoefficients.homeo B v (Q.rows v (oriented g j.1) j.2.1 j.2.2.1) j.2.2.2

theorem entries_closed : IsClosedEmbedding (Q.entries v) := by
  let read := fun x : Entry → P => fun i j : Fin 3 =>
    (IntegralCoefficients.homeo B v).symm (fun k => x (false,i,j,k))
  have cr : Continuous read := continuous_pi fun i => continuous_pi fun j =>
    (IntegralCoefficients.homeo B v).symm.continuous.comp (continuous_pi fun _ => continuous_apply _)
  have ct : Continuous (Q.entries v) := by
    apply continuous_pi
    intro j
    exact (continuous_apply j.2.2.2).comp ((IntegralCoefficients.homeo B v).continuous.comp
      ((continuous_apply_apply j.2.1 j.2.2.1).comp ((Q.rows_closed v).continuous.comp
        (oriented_continuous j.1))))
  apply closed_of_recovery ct cr
  have eq : read ∘ Q.entries v = Q.rows v := funext fun g => funext fun i => funext fun j =>
    (IntegralCoefficients.homeo B v).symm_apply_apply _
  rw [eq]
  exact Q.rows_closed v

theorem standard_entries (std : Q.standard) :
    ∀ᶠ w in cofinite, ∀ g, g ∈ M.K w ↔ ∀ j, Q.entries w g j ∈ w.adicCompletionIntegers F := by
  filter_upwards [std] with w hw
  intro g
  rw [hw]
  have equiv (y : M.G w) : Q.integral w y ↔ ∀ i j k,
      IntegralCoefficients.homeo B w (Q.rows w y i j) k ∈ w.adicCompletionIntegers F := by
    refine forall_congr' fun i => forall_congr' fun j => ?_
    change Q.rows w y i j ∈ IntegralCoefficients.lattice B w ↔ _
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

end
end ACSP.Arithmetic.AmbientPlane.LocalActions
