import ACSP.CurveStabilizer

/-! # The row describing the local Tate vector of a quaternionic column -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton Module Topology
open NumberField IsDedekindDomain Filter Inversion.Integrality
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

variable {F D I J : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {B : QuaternionModel F D} {d : I → Fˣ}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "L" => FiniteIsometries.groups B d
local notation "δ" => FiniteIsometries.diagonal B d
local notation "Mat" => Matrix (I × J) (I × J) Rational
local notation "G" => Form.group (hermitian d B)
open SplitUnitary Inversion HamiltonCurve Sp Sp.Parameter Matrix
open scoped Classical
variable {k X : Type} [Field k] [CharP k 2] [AddCommGroup X]
    {S : Choices B d} {T₀ : TatePower F I k J} {w : Omega k}
    {ρ : (B.hermitian d).group →* Matrix J J Rational}

variable (S : Choices B d) (v : OddPlace F)
local notation "Kᵥ" => FieldAt v
local notation "σᵥ" => algebraMap F (FieldAt v)
local notation "Cᵥ" => B.localModel (algebraMap F (FieldAt v))
local notation "Dᵥ" => B.completed v.val
local notation "dᵥ" => localDiagonal d (algebraMap F (FieldAt v))
local notation "Rᵥ" => standardRows (Cᵥ) (dᵥ) (Integral.δ (S.split v)) (Integral.adj (S.split v))
local notation "cᵥ" => S.scale v.val


namespace Choices

def readRow : (I → Dᵥ) →+ Vec I Kᵥ where
  toFun x := Sp.Parameter.scale (cᵥ)⁻¹ ((Rᵥ).rows x 0)
  map_zero' := by rw [map_zero,Pi.zero_apply,map_zero]
  map_add' x y := by rw [map_add,Pi.add_apply,map_add]

theorem readRow_onto : Function.Surjective (S.readRow v) := by
  intro y
  refine ⟨(Rᵥ).rows.symm (fun _ => Sp.Parameter.scale (cᵥ) y),?_⟩
  change Sp.Parameter.scale (cᵥ)⁻¹ ((Rᵥ).rows _ 0) = _
  rw [AddEquiv.apply_symm_apply]
  exact Sp.Parameter.undo _ _

theorem readRow_act (g : G) (x : I → Dᵥ) :
    S.readRow v ((B.localGroup d σᵥ g).val x) =
      Sp.act ((S.place v).factor.proj ((δ) g)) (S.readRow v x) := by
  let a := (S.place v).factor.proj ((δ) g)
  have image : (Rᵥ).equiv (Sp.Parameter.change (cᵥ) a) = B.localGroup d σᵥ g := by
    let e := (S.split v).chart d (cᵥ)
    have eq : e a = (FiniteIsometries.factors B d).loc v.val g :=
      e.apply_symm_apply _
    exact (congrArg ((FiniteIsometries.factors B d).model v.val) eq).trans
      ((FiniteIsometries.factors B d).loc_apply v.val g)
  have hr : (Rᵥ).rows ((B.localGroup d σᵥ g).val x) 0 =
      Sp.act (Sp.Parameter.change (cᵥ) a) ((Rᵥ).rows x 0) := by
    rw [← image]
    exact (Rᵥ).action_rows _ _ _
  change Sp.Parameter.scale (cᵥ)⁻¹ ((Rᵥ).rows _ 0) =
    Sp.act a (Sp.Parameter.scale (cᵥ)⁻¹ ((Rᵥ).rows x 0))
  rw [hr]
  have h := Sp.Parameter.change_act (cᵥ) a (Sp.Parameter.scale (cᵥ)⁻¹ ((Rᵥ).rows x 0))
  rw [Sp.Parameter.back] at h
  rw [h,Sp.Parameter.undo]

end Choices


end
end ACSP.Arithmetic.HamiltonSplit

