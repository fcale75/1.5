import ACSP.DefiniteTruncation
import ACSP.HamiltonFullGeneration

/-! # Finite generation in degree one for all definite quaternion algebras -/
namespace ACSP.Arithmetic.IntegralRows
open Hermitian Hermitian.QuaternionModel Module NumberField Inversion.Index SmallVector
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [IsTotallyReal F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) (I : Type)
local notation "R" => RingOfIntegers.basis F
local notation "J" => Free.ChooseBasisIndex ℤ (𝓞 F)
local notation "T" => (I × Fin 4 × J)
local notation "σ" => real (integralBasis F)
local notation "V" => space B I
local notation "u" => embed B I
variable [Fintype I] (d : I → Fˣ)
local notation "X" => RealIsometries.full B d
local notation "C" => changeBasis B I
local notation "P" => pairing B d u
open scoped Classical
local notation "W" => ((T → ℝ) × (T → ℝ))
local notation "f" => motion B I d
variable (s : Free.ChooseBasisIndex ℤ (𝓞 F)) (i : I)
local notation "A" => B.localModel (σ s)
local notation "N" => nullVectors B I d
local notation "H" => B.hermitian d
local notation "D₀" => localDiagonal d (σ s)
open RealIsometries LocalIsometry
local notation "q" => axisNorm B I s i
local notation "l" => height B I d q

variable [DecidableEq I] [Nonempty I]

theorem definite_of_slices (hd : B.definite)
    (degree : finrank ℚ F = 1) (neg : (D₀ i).val < 0)
    (pos : ∀ j, j ≠ i → 0 < (D₀ j).val)
    (slice : ∀ r : ℝ, 0 < r → ∀ x : I → B.Local (σ s), x ≠ 0 →
      ((A).hermitian D₀).h x x = 0 →
      IsPreconnected {g : X | norm A (act (g (σ s)) x i) = r}) :
    Generated (FiniteIsometries.diagonal B d) := by
  have card : Fintype.card J = 1 := (finrank_eq_card_basis (integralBasis F)).symm.trans degree
  have : Subsingleton J := Fintype.card_le_one_iff_subsingleton.mp card.le
  have unique (τ : F →+* ℝ) : τ = σ s := by
    obtain ⟨t,rfl⟩ := (real_bijective (integralBasis F)).surjective τ
    rw [Subsingleton.elim t s]
  have sc (τ : F →+* ℝ) : SimplyConnectedSpace (points B d τ) := by
    rw [unique τ]
    exact one_negative_group A D₀ (hd _).1 (hd _).2 i neg pos
  have lc (τ : F →+* ℝ) : LocallyPathConnectedSpace (points B d τ) :=
    IsometryPath.locally_connected (B.localModel τ) (localDiagonal d τ)
  have sig : Signature (B.hermitian d) (σ s) (Pi.basisFun D I i) (d i).val :=
    diagonal_signature hd i neg pos (fun τ ne => (ne (unique τ)).elim)
  apply definite_by_heights B I d q hd (axis_continuous B I s i) (axis_zero B I s i)
    (axis_small B I d s i hd pos) _ (axis_order B I d s i hd pos sig)
  intro r hr z
  simp_rw [height_eq]
  apply slice r hr
  · intro eq
    apply z.property.1
    apply faithful B I
    rw [map_zero]
    funext j
    exact (B.toLocal (σ s)).injective ((congrFun eq j).trans (map_zero _).symm)
  rw [local_form]
  exact (congrArg (B.toLocal (σ s)) z.property.2).trans (map_zero _)

end
end ACSP.Arithmetic.IntegralRows

namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Module NumberField Inversion.Index
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D V : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [DivisionRing D] [StarRing D] [Algebra F D]
    [AddCommGroup V] [Module D V] [FiniteDimensional D V]
    {B : QuaternionModel F D} {H : Form D V} {σ : F →+* ℝ} {e : V} {a : F} {m : ℕ}
    (sig : Signature H σ e a) (norm : B.NormTheorem) (dim : 3 + m = finrank D V)
    (hd : B.definite)


include hd in
theorem generated_degree_one (degree : finrank ℚ F = 1) : Generated (isometryDiagonal sig norm dim) := by
  let b := integralBasis F
  obtain ⟨s,hs⟩ := (real_bijective b).surjective σ
  have card : Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F)) = 1 :=
    (finrank_eq_card_basis b).symm.trans degree
  have : Subsingleton (Free.ChooseBasisIndex ℤ (𝓞 F)) :=
    Fintype.card_le_one_iff_subsingleton.mp card.le
  let i : Fin 3 ⊕ Fin m := .inl 0
  let d := sig.diagonal m
  let τ := real b s
  have neg : τ (d i).val < 0 := by
    have he : (d i).val = a := by simp [d,i,Signature.diagonal,oneNegative]
    rw [he,show τ = σ from hs]
    exact sig.2.1
  have pos (k) (h : k ≠ i) : 0 < τ (d k).val := by
    rw [show (d k) = 1 from positive_entries _ _ _ h,Units.val_one,map_one]
    exact zero_lt_one
  apply Generated.coordinates (FiniteIsometries.diagonal B d) (sig.coordinates norm dim).symm
  apply IntegralRows.definite_of_slices B _ d s i hd degree neg pos
  intro r hr x _ xx
  let : Unique (F →+* ℝ) := {
    default := τ
    uniq := fun ν => by
      obtain ⟨t,rfl⟩ := (real_bijective b).surjective ν
      exact congrArg (real b) (Subsingleton.elim t s) }
  let e := Homeomorph.piUnique (RealIsometries.points B d)
  let S := {g : RealIsometries.points B d τ |
    RealIsometries.norm (B.localModel τ) (LocalIsometry.act g x i) = r}
  change IsPreconnected (e ⁻¹' S)
  apply e.isInducing.isPreconnected_image.mp
  rw [Set.image_preimage_eq _ e.surjective]
  exact RealIsometries.horosphere (B.localModel τ) (localDiagonal d τ) i (hd τ).1 (hd τ).2
    pos r hr x xx

end
end ACSP.Arithmetic.HamiltonSplit
