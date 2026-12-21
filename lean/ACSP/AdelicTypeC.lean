import ACSP.GeometricTypeC
import ACSP.SplitRankCentrality
import ACSP.RealIsometries

/-! # The rational and adelic groups in the type C theorems -/
namespace ACSP.Arithmetic.FiniteIsometries
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
  Regular.normed Regular.algebra Regular.complete Regular.conjugation
noncomputable section
variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Fintype I] [DecidableEq I]
    (B : QuaternionModel F D) (d : I → Fˣ)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "s" => RingHom.id F

/-- The adelic diagonal is induced by scalar extension on a form of Sp. -/
def AdelicTypeC : Prop :=
  ScalarPoints.GeometricTypeC B.a B.b d ∧
  ∃ e : (B.hermitian d).group ≃* (ScalarPoints.diagonal B.a B.b (RingHom.id F) d).group,
    (∀ (v : Pl) (g : (B.hermitian d).group),
      let j := algebraMap F (v.adicCompletion F)
      ScalarPoints.push B.a B.b d s j j rfl (e g) =
        (factors B d).model v (diagonal B d g v)) ∧
    (∀ (j : F →+* ℝ) (g : (B.hermitian d).group),
      ScalarPoints.push B.a B.b d s j j rfl (e g) =
        LocalIsometry.model (B.localModel j) (localDiagonal d j) (RealIsometries.diagonal B d g j))

theorem adelic_type_c (σ : F →+* ℝ) (hd : B.definite) : AdelicTypeC B d := by
  have na : B.a ≠ 0 := fun h => (hd σ).1.ne (by rw [h,map_zero])
  have nb : B.b ≠ 0 := fun h => (hd σ).2.ne (by rw [h,map_zero])
  refine ⟨ScalarPoints.geometric_type_c B.a B.b d na nb,ScalarPoints.rational d B,?_,?_⟩
  · intro v g
    exact (ScalarPoints.rational_local d B (algebraMap F (v.adicCompletion F)) g).trans
      ((factors B d).loc_apply v g).symm
  intro j g
  exact ScalarPoints.rational_local d B j g

/-- Input only for groups of type C with at least two quaternionic coordinates.
Both split rank hypotheses are checked separately. -/
def TypeCCentrality (σ : F →+* ℝ) : Prop :=
  2 ≤ Fintype.card I → AdelicTypeC B d → CentralityAtRankTwo B d σ

variable {B d} {σ : F →+* ℝ}

theorem TypeCCentrality.rank [Nontrivial I] (h : TypeCCentrality B d σ) (hd : B.definite) :
    CentralityAtRankTwo B d σ :=
  h (Fintype.one_lt_card_iff_nontrivial.mpr inferInstance) (adelic_type_c B d σ hd)

end
end ACSP.Arithmetic.FiniteIsometries
