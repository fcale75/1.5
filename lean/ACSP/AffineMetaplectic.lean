import ACSP.AffineCentrality
import ACSP.BorelCoordinateChange
import ACSP.QuaternionicTypeC

/-! # The metaplectic input for scalar extension from the ground field -/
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

open Kernel
namespace Affine
variable (a b : F)

abbrev arch (τ : F →+* ℝ) := (ScalarPoints.diagonal a b τ d).group

abbrev realTopology (τ : F →+* ℝ) : TopologicalSpace (arch d a b τ) :=
  TopologicalSpace.induced
    (fun g : arch d a b τ => fun i => g.val (Pi.basisFun (ScalarPoints.Coeff a b τ) I i))
    inferInstance

def allPlaces := (mapToAdeles d a b).prod (MonoidHom.pi fun τ : F →+* ℝ =>
  ScalarPoints.push a b d (RingHom.id F) τ τ rfl)

def metaplectic : Prop :=
  2 ≤ Fintype.card I → ScalarPoints.AffineForm a b d → ScalarPoints.GeometricTypeC a b d →
    letI := TopologicalSpace.induced (entries (R := A) a b d) inferInstance
    letI : ∀ τ, TopologicalSpace (arch d a b τ) := realTopology d a b
    Nonempty (MeasurableMeta (allPlaces d a b) ≃+ RootDual F)

end Affine

theorem from_affine_meta (h : Affine.metaplectic d B.a B.b) :
    TypeCMetaplectic B d := by
  intro n typ
  let _ := TopologicalSpace.induced (entries (R := A) B.a B.b d) inferInstance
  let _ : ∀ τ, TopologicalSpace (Affine.arch d B.a B.b τ) := Affine.realTopology d B.a B.b
  let e := inCoordinates (adelicPoints B d) (entries (R := A) B.a B.b d) (adelic_topology B d)
  let r : RealIsometries.full B d ≃ₜ* (∀ τ, Affine.arch d B.a B.b τ) :=
    ⟨MulEquiv.refl _,continuous_id,continuous_id⟩
  let y : (M).H × RealIsometries.full B d ≃ₜ*
      (herm B.a B.b d A).group × (∀ τ, Affine.arch d B.a B.b τ) :=
    ⟨e.toMulEquiv.prodCongr r.toMulEquiv,e.continuous.prodMap r.continuous,
      e.symm.continuous.prodMap r.symm.continuous⟩
  have sq (g : (B.hermitian d).group) :
      y (((diagonal B d).prod (RealIsometries.diagonal B d)) g) =
        Affine.allPlaces d B.a B.b (ScalarPoints.rational d B g) := by
    apply Prod.ext
    · exact (adelicPoints B d).symm_apply_eq.mpr (adelic_diagonal B d g).symm
    exact funext fun τ => (ScalarPoints.rational_local d B τ g).symm
  let u := changeMeasurable (Affine.allPlaces d B.a B.b)
    ((diagonal B d).prod (RealIsometries.diagonal B d)) (ScalarPoints.rational d B) y sq
  obtain ⟨k⟩ := h n (ScalarPoints.affine_form B.a B.b d) typ.1
  exact ⟨u.symm.trans k⟩

end
end ACSP.Arithmetic.FiniteIsometries
