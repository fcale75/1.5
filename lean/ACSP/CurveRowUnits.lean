import ACSP.CurvePlaneFamily
import ACSP.CurveTateFactors

/-! # Recovering the unweighted first row from symplectic coordinates -/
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



namespace CurvePlane


def weights (d : I → Fˣ) (v : OddPlace F) : I ⊕ I → (FieldAt v)ˣ :=
  Sum.elim (fun _ => OddPlace.idele F v.val)
    (fun i => (localDiagonal d (algebraMap F (FieldAt v)) i)⁻¹)

omit [DecidableEq I] in
theorem almost_units (d : I → Fˣ) : ∀ᶠ t in cofinite, ∀ i,
    (weights d t i).val ∈ ringAt t ∧ (weights d t i).inv ∈ ringAt t := by
  have a : ∀ᶠ t : Pl in cofinite, ∀ i, let x := localDiagonal d (algebraMap F (t.adicCompletion F)) i
      x.val ∈ t.adicCompletionIntegers F ∧ x.inv ∈ t.adicCompletionIntegers F := by
    apply eventually_all.mpr
    intro i
    filter_upwards [FiniteQuaternions.integral_both (d i).val] with t ht
    refine ⟨ht.1,?_⟩
    change algebraMap F (t.adicCompletion F) (d i).inv ∈ _
    rw [Units.inv_eq_val_inv,Units.val_inv_eq_inv_val,map_inv₀]
    exact ht.2
  have tend : Tendsto (fun t : OddPlace F => t.val) cofinite cofinite :=
    Subtype.val_injective.tendsto_cofinite
  filter_upwards [tend.eventually a,tend.eventually (OddPlace.idele F).eventually] with t h h'
  rintro (i|i)
  · exact ⟨h'.1,h'.2⟩
  · exact ⟨(h i).2,(h i).1⟩

omit [Fintype J] [DecidableEq J] in
theorem first_row (h : S.scale = OddPlace.idele F) (x : I → Dᵥ) (i : I) :
    entries v i (OddFamily.unscale (weights d) v (S.readRow v x)) = (S.split v).δ (x i) 0 := by
  funext j
  fin_cases j
  · change (OddPlace.idele F v.val).val * ((S.scale v.val).inv * ((Rᵥ).rows x 0 (.inl i))) = _
    rw [h,← mul_assoc,Units.val_inv,one_mul]
    exact row_left (S.split v).δ.toRingEquiv (dᵥ) x 0 i
  · change ((dᵥ) i).inv * ((Rᵥ).rows x 0 (.inr i)) = _
    have e : (Rᵥ).rows x 0 (.inr i) = ((dᵥ) i).val * (S.split v).δ (x i) 0 1 :=
      row_right (S.split v).δ.toRingEquiv (dᵥ) x 0 i
    rw [e,← mul_assoc,Units.inv_val,one_mul]
    rfl

end CurvePlane

end
end ACSP.Arithmetic.HamiltonSplit

