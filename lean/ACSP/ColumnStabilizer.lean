import ACSP.FiberValues

/-!
# The stabilizer of the first frequency column

On the first twisted quotient, it suffices to check the subgroup
fixing both the row and the column. If A fixes the row and D halves
the complementary coordinates, then A D⁻¹ A⁻¹ D A fixes both. On the
quotient D acts trivially, so this element acts as A.
-/
namespace ACSP.Sp
open Matrix
open scoped Matrix

variable {P k V : Type*} [Field P] [Field k] [AddCommGroup V] [Module k V]

def fixesRow (A : GL (Fin 3) P) : Prop := A.valᵀ *ᵥ first P = first P
def fixesCol (A : GL (Fin 3) P) : Prop := A.val *ᵥ first P = first P

theorem fixesRow.mul {A B : GL (Fin 3) P} (a : fixesRow A) (b : fixesRow B) :
    fixesRow (A*B) := by
  unfold fixesRow at *
  rw [Units.val_mul,transpose_mul,← mulVec_mulVec,a,b]

theorem fixesRow.inv {A : GL (Fin 3) P} (a : fixesRow A) : fixesRow A⁻¹ := by
  have e := move_back A (first P)
  rw [show A.valᵀ *ᵥ first P = first P from a] at e
  exact e

theorem fixesCol.inv {A : GL (Fin 3) P} (a : fixesCol A) : fixesCol A⁻¹ := by
  have e : (A⁻¹).val *ᵥ (A.val *ᵥ first P) = first P := by
    rw [mulVec_mulVec,Units.inv_mul,one_mulVec]
  rw [show A.val *ᵥ first P = first P from a] at e
  exact e

theorem fixesRow.entry {A : GL (Fin 3) P} (a : fixesRow A) :
    (A.val *ᵥ first P) 0 = 1 := by
  have e := congrFun a 0
  simpa [first,mulVec_single_one,Matrix.col] using e

theorem halve [NeZero (2 : P)] :
    ∃ D : GL (Fin 3) P, fixesRow D ∧ fixesCol D ∧
      ∀ v : Fin 3 → P, v 0 = 1 → D.val *ᵥ v = (2:P)⁻¹ • (v + first P) := by
  let d := fun i : Fin 3 => if i = 0 then (1:P) else (2:P)⁻¹
  have unit : IsUnit (diagonal d) := by
    rw [Matrix.isUnit_diagonal]
    have nz (i : Fin 3) : d i ≠ 0 := by
      unfold d
      split
      · exact one_ne_zero
      · exact inv_ne_zero (NeZero.ne _)
    exact ⟨⟨d,d⁻¹,funext (fun i => mul_inv_cancel₀ (nz i)),
      funext (fun i => inv_mul_cancel₀ (nz i))⟩,rfl⟩
  obtain ⟨D,hD⟩ := unit
  have col : fixesCol D := by
    unfold fixesCol
    rw [hD]
    ext i
    rw [mulVec_diagonal]
    by_cases h : i = 0 <;> simp [d,first,h]
  refine ⟨D,?_,col,?_⟩
  · unfold fixesRow
    rw [hD,diagonal_transpose,← hD]
    exact col
  intro v hv
  rw [hD]
  ext i
  rw [mulVec_diagonal]
  by_cases h : i = 0
  · subst i
    simp [d,first,hv,one_add_one_eq_two,inv_mul_cancel₀ (NeZero.ne (2:P))]
  · simp [d,first,h]

theorem column_block [NeZero (2 : P)] {A : GL (Fin 3) P} (ha : fixesRow A)
    {D : GL (Fin 3) P} (half : ∀ v : Fin 3 → P, v 0 = 1 →
      D.val *ᵥ v = (2:P)⁻¹ • (v + first P)) :
    fixesCol (A * D⁻¹ * A⁻¹ * D * A) := by
  have e : D.val *ᵥ (A.val *ᵥ first P) = A.val *ᵥ (D.val *ᵥ ((A⁻¹).val *ᵥ first P)) := by
    rw [half _ ha.entry,half _ ha.inv.entry,mulVec_smul,mulVec_add,
      mulVec_mulVec,Units.mul_inv,one_mulVec,add_comm]
  unfold fixesCol
  simp only [Units.val_mul,← mulVec_mulVec]
  rw [e,mulVec_mulVec _ (A⁻¹).val,Units.inv_mul,one_mulVec,
    mulVec_mulVec _ (D⁻¹).val,Units.inv_mul,one_mulVec,mulVec_mulVec,Units.mul_inv,one_mulVec]

variable {ψ : P → kˣ} (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (ρ : GroupSp (Fin 3) P →* V ≃ₗ[k] V) (c : P)

theorem respect {A : GL (Fin 3) P} (h : fixesRow A)
    {x y : V} (eq : (atFirst add ρ c).mkQ x = (atFirst add ρ c).mkQ y) :
    value add ρ c A x = value add ρ c A y := by
  by_contra ne
  have h' := (detects add ρ c A (x-y)).mp (by rw [map_sub]; exact sub_ne_zero.mpr ne)
  rw [show A.valᵀ *ᵥ first P = first P from h] at h'
  apply h'
  change (atFirst add ρ c).mkQ (x-y) = 0
  rw [map_sub,eq,sub_self]

theorem stabilizer [NeZero (2 : P)]
    (small : ∀ A : GL (Fin 3) P, fixesRow A → fixesCol A →
      ∀ x : V, value add ρ c A x = (atFirst add ρ c).mkQ x) :
    StabTrivial add ρ c := by
  intro A ha x
  change fixesRow A at ha
  obtain ⟨D,dr,dc,half⟩ := halve (P := P)
  have remove (B C : GL (Fin 3) P) (hb : fixesRow B)
      (cr : fixesRow C) (cc : fixesCol C) (v : V) :
      value add ρ c (B*C) v = value add ρ c B v := by
    rw [mul_value]
    exact respect add ρ c hb (small C cr cc v)
  have e := small (A * D⁻¹ * A⁻¹ * D * A)
    ((((ha.mul dr.inv).mul ha.inv).mul dr).mul ha) (column_block ha half) x
  rw [mul_value,remove _ _ ((ha.mul dr.inv).mul ha.inv) dr dc,
    mul_value,remove _ _ ha dr.inv dc.inv,← mul_value,← mul_value,
    mul_inv_cancel,one_mul] at e
  exact e

end ACSP.Sp
