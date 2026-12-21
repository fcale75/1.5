import ACSP.AlbertChartAction

/-! # The image of a coordinate idempotent under a point symmetry -/
namespace ACSP.Cayley.Double
open Matrix Coordinates Module
noncomputable section

variable {O : Type} [NonAssocRing O]

theorem symmetry_axis_entry (p : Mat O) (sq : p * p = p) (i j k : Fin 3) :
    symmetry p (single i i 1) j k =
      (p j i + p j i - (1 : Mat O) j i) * (p i k + p i k - (1 : Mat O) i k) := by
  let a : Mat O := single i i 1
  have l (q : Mat O) (u v : Fin 3) :
      (a * q) u v = if i = u then q i v else 0 := by
    by_cases h : i = u <;> simp [a,Matrix.mul_apply,single_apply,ite_mul,h]
  have r (q : Mat O) (u v : Fin 3) :
      (q * a) u v = if i = v then q u i else 0 := by
    by_cases h : i = v <;> simp [a,Matrix.mul_apply,single_apply,mul_ite,h]
  have h₁ : (p * (p * a)) j k = (p * a) j k := by
    rw [Matrix.mul_apply]
    simp only [r,mul_ite,mul_zero,← Finset.ite_sum_zero,← Matrix.mul_apply,sq]
  have h₂ : (a * p * p) j k = (a * p) j k := by
    rw [Matrix.mul_apply]
    simp only [l,ite_mul,zero_mul,← Finset.ite_sum_zero,← Matrix.mul_apply,sq]
  have h₃ : (p * (a * p)) j k = p j i * p i k := by
    rw [Matrix.mul_apply]
    simp [l,mul_ite]
  have h₄ : (p * a * p) j k = p j i * p i k := by
    rw [Matrix.mul_apply]
    simp [r,ite_mul]
  change symmetry p a j k = _
  simp only [symmetry,Coordinates.peirce,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
    Matrix.sub_apply,Matrix.add_apply,h₁,h₂,h₃,h₄,l,r]
  by_cases u : i = j
  · subst j
    by_cases v : i = k
    · subst k
      simp [a,sub_mul,mul_sub,add_mul,mul_add]
      abel
    simp [a,v,sub_mul,add_mul,mul_add]
  by_cases v : i = k
  · subst k
    simp [a,u,Ne.symm u,mul_sub,add_mul,mul_add]
    abel
  simp [a,u,v,Ne.symm u,add_mul,mul_add]

variable {F : Type} [Field F] [CharZero F] [Module F O] [StarRing O]
    [IsScalarTower F O O] [SMulCommClass F O O] [Nontrivial O] [FiniteDimensional F O]
    (M : Composition F O) {h : Fin 3 → Fˣ} {x : Fin 3 → O}

theorem projector_square (dim : finrank F O = 8) (ani : ∀ y : O, y ≠ 0 → M.norm y ≠ 0)
    (i : Fin 3) (real : x i = M.re (x i) • (1:O)) (nl : columnLength M h x ≠ 0) :
    projector M h x * projector M h x = projector M h x := by
  obtain ⟨D,r,st,al,B,C,z,hz⟩ := Composition.containing_column dim ani x i real
  let q := projector M h x
  have idem : C.first q * C.first q = C.first q := chart_idempotent M C hz nl
  have ent (j k) : C.incl (C.first q j k) = q j k := by
    change C.incl (C.pair (projector M h x j k)).1 = projector M h x j k
    rw [← chart_entry M C hz,C.pair_incl]
  refine Matrix.ext fun j k => ?_
  have a := congrArg (fun p => C.incl (p j k)) idem
  change (q * q) j k = q j k
  simpa only [Matrix.mul_apply,map_sum,← C.incl_mul,ent] using a

end
end ACSP.Cayley.Double
