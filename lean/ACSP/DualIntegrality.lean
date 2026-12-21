import ACSP.SplitIntegralEntries
import ACSP.LabelMaps

/-!
# Integrality on the conjugate summand for an arbitrary Gram matrix

The auxiliary prime may divide an entry of the Gram matrix. After
increasing the depth, conjugation by the transpose of that matrix
takes the inverse into the integral subgroup. No uniform bound on
this depth is needed.
-/
namespace ACSP.Picard.Sim
open Matrix Shear Ball
open scoped Matrix
noncomputable section
variable {E I : Type} [Field E] [StarRing E] [Algebra ℚ E] {t q : ℕ} [Fact t.Prime]
    (H : GL (Fin 3) E) (σ : I → E →+* ℚ_[t])

def transposeGL (A : GL (Fin 3) E) : GL (Fin 3) E where
  val := A.valᵀ
  inv := A.invᵀ
  val_inv := by rw [← transpose_mul,A.inv_val,transpose_one]
  inv_val := by rw [← transpose_mul,A.val_inv,transpose_one]

theorem conjugate_transpose (x : GU H.val) (one : x.val.1 = 1) :
    ((starRingEnd E).mapMatrix x.val.2.val)ᵀ =
      (transposeGL H * x.val.2⁻¹ * (transposeGL H)⁻¹).val := by
  have h : x.val.2.valᵀ * H.val * (starRingEnd E).mapMatrix x.val.2.val =
      (algebraMap ℚ E x.val.1.val) • H.val := x.property
  rw [one,Units.val_one,map_one,one_smul] at h
  have e := congrArg (fun M => H.inv * (x.val.2⁻¹).valᵀ * M) h
  rw [← mul_assoc,← mul_assoc,mul_assoc H.inv _ x.val.2.valᵀ,← transpose_mul,
    ← Units.val_mul,mul_inv_cancel,Units.val_one,transpose_one,mul_one,H.inv_val,one_mul] at e
  rw [e,transpose_mul,transpose_mul,transpose_transpose,← mul_assoc]
  rfl

def dualChange : GroupAt ℚ_[t] I := (1,fun i => GeneralLinearGroup.map (σ i) (transposeGL H))

theorem conjugate_deep [Finite I] :
    ∃ n : ℕ, ∀ x : GU H.val, x.val.1 = 1 →
      atSplit σ (fun _ => 1) x.val ∈ fullLevel t I n →
      ∀ i j l, σ i (star (x.val.2.val j l)) ∈ PadicInt.subring t := by
  obtain ⟨n,h⟩ := (Admits.deep 0 (dualChange H σ)⁻¹).exists
  refine ⟨n,?_⟩
  intro x one deep i j l
  let y : Pairs E := (1,transposeGL H * x.val.2⁻¹ * (transposeGL H)⁻¹)
  have e : atSplit σ (fun _ => 1) y = dualChange H σ * (atSplit σ (fun _ => 1) x.val)⁻¹ *
      (dualChange H σ)⁻¹ := by
    apply Prod.ext
    · simp [y,atSplit,dualChange,one]
    funext u
    simp [y,atSplit,dualChange]
  have hy : atSplit σ (fun _ => 1) y ∈ fullLevel t I 0 := by
    rw [e]
    simpa only [inv_inv] using h _ ((fullLevel t I n).inv_mem deep)
  have eq := split_integral hy i l j
  change σ i ((transposeGL H * x.val.2⁻¹ * (transposeGL H)⁻¹).val l j) ∈ _ at eq
  rw [← conjugate_transpose H x one] at eq
  exact eq

end
end ACSP.Picard.Sim
