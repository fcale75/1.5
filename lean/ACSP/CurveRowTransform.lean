import ACSP.CurveRowConjugate

/-! # An integral change of row coordinates intertwining both generators -/
namespace ACSP.Arithmetic.HamiltonSplit
open Matrix SplitUnitary
noncomputable section
open scoped Matrix Classical
namespace RowPair
variable {R : Type} [Field R] {A B M N : Two R}


variable (O : Subring R)

def Integral (X : Two R) : Prop := ∀ i j, X i j ∈ O

def change (C : GL (Fin 2) O) : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R) where
  toFun x := x ᵥ* O.subtype.mapMatrix C.val
  invFun x := x ᵥ* O.subtype.mapMatrix C.inv
  map_add' := add_vecMul _
  map_smul' a x := smul_vecMul a x _
  left_inv x := by dsimp only; rw [vecMul_vecMul,← map_mul,C.val_inv,map_one,vecMul_one]
  right_inv x := by dsimp only; rw [vecMul_vecMul,← map_mul,C.inv_val,map_one,vecMul_one]

theorem change_integral (C : GL (Fin 2) O) (x : Fin 2 → R) :
    (∀ i, change O C x i ∈ O) ↔ ∀ i, x i ∈ O := by
  have mem (X : Two O) {y : Fin 2 → R} (h : ∀ i, y i ∈ O) (j : Fin 2) :
      (y ᵥ* O.subtype.mapMatrix X) j ∈ O :=
    by
      change ∑ i, y i * (X i j).val ∈ O
      exact O.sum_mem fun i _ => O.mul_mem (h i) (X i j).property
  refine ⟨fun h => ?_,mem C.val⟩
  have h' : ∀ i, (change O C).symm (change O C x) i ∈ O := mem C.inv h
  rwa [LinearEquiv.symm_apply_apply] at h'

theorem restrict {X : Two R} (h : Integral O X) :
    ∃ Y : Two O, O.subtype.mapMatrix Y = X :=
  ⟨Matrix.of fun i j => (⟨X i j,h i j⟩ : O),rfl⟩

theorem transform [IsLocalRing O] (two : IsUnit (2 : O))
    (h : Relations A B) (g : Relations M N)
    (a : Integral O A) (b : Integral O B) (m : Integral O M) (n : Integral O N) :
    ∃ T : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R),
      (∀ x, (∀ i, T x i ∈ O) ↔ ∀ i, x i ∈ O) ∧
      (∀ x, T (x ᵥ* A) = T x ᵥ* M) ∧ (∀ x, T (x ᵥ* B) = T x ᵥ* N) := by
  obtain ⟨A₀,rfl⟩ := restrict O a
  obtain ⟨B₀,rfl⟩ := restrict O b
  obtain ⟨M₀,rfl⟩ := restrict O m
  obtain ⟨N₀,rfl⟩ := restrict O n
  obtain ⟨C,h₁,h₂⟩ := conjugate two
    (Relations.reflect _ Subtype.val_injective h) (Relations.reflect _ Subtype.val_injective g)
  refine ⟨change O C,change_integral O C,fun x => ?_,fun x => ?_⟩
  · change (_ ᵥ* _) ᵥ* O.subtype.mapMatrix C.val =
      (x ᵥ* O.subtype.mapMatrix C.val) ᵥ* O.subtype.mapMatrix M₀
    rw [vecMul_vecMul,vecMul_vecMul,← map_mul,← map_mul,h₁]
  · change (_ ᵥ* _) ᵥ* O.subtype.mapMatrix C.val =
      (x ᵥ* O.subtype.mapMatrix C.val) ᵥ* O.subtype.mapMatrix N₀
    rw [vecMul_vecMul,vecMul_vecMul,← map_mul,← map_mul,h₂]

end RowPair

end
end ACSP.Arithmetic.HamiltonSplit

