import ACSP.RegularShear

/-!
# The principal quotient modulo scalars at an odd place

Subtract half the trace, then correct the bottom right entry of a
lift to make its determinant exactly one. Pairing with a trace-zero
matrix is unchanged by the scalar correction.
-/
namespace ACSP.Balls
open Sp.Line Matrix
noncomputable section
variable {F R : Type} [CommRing R] [Field F]

theorem lift_traceless (r : R →+* F) (onto : Function.Surjective r)
    (units : ∀ a, r a ≠ 0 → IsUnit a) {b : R} (zero : r b = 0)
    (X : Matrix (Fin 2) (Fin 2) F) (tr : X.trace = 0) :
    ∃ Y : Matrix (Fin 2) (Fin 2) R, Y.map r = X ∧
      (1 + b • Y).det = 1 := by
  obtain ⟨a,ha⟩ := onto (X 0 0)
  obtain ⟨u,hu⟩ := onto (X 0 1)
  obtain ⟨v,hv⟩ := onto (X 1 0)
  have unit : IsUnit (1+b*a) := units _ (by simp [zero])
  obtain ⟨d,hd⟩ := unit.exists_right_inv
  have rd : r d = 1 := by simpa [zero] using congrArg r hd
  refine ⟨!![a,u;v,d*(b*u*v-a)],?_,?_⟩
  · rw [trace_fin_two] at tr
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [zero,rd,ha,hu,hv,eq_neg_of_add_eq_zero_right tr]
  simp [det_fin_two,one_apply]
  linear_combination b*(b*u*v-a) * hd

theorem subtract_scalar {M : Matrix (Fin 2) (Fin 2) F} (tr : M.trace = 0)
    (odd : (2:F) ≠ 0) (X : Matrix (Fin 2) (Fin 2) F) :
    ∃ (Y : Matrix (Fin 2) (Fin 2) F) (s : F), Y.trace = 0 ∧
      X = Y + s • (1 : Matrix (Fin 2) (Fin 2) F) ∧ (M*Y).trace = (M*X).trace := by
  let s := X.trace / 2
  refine ⟨X - s • (1 : Matrix (Fin 2) (Fin 2) F),s,?_,(sub_add_cancel _ _).symm,?_⟩
  · rw [trace_sub,trace_smul,trace_one,smul_eq_mul,Fintype.card_fin,Nat.cast_ofNat,
      div_mul_cancel₀ _ odd,sub_self]
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,trace_sub,trace_smul,tr,smul_zero,sub_zero]

namespace OddPlace
variable {T k : Type} [Group T] [TopologicalSpace T] [Field k] {Δ : Subgroup T}
    (v : OddPlace T k Δ)

theorem lift_layer (m : ℕ) (units : ∀ a, v.red a ≠ 0 → IsUnit a)
    (zero : v.red ⟨_,v.int⟩ = 0) (odd : (2:v.F) ≠ 0)
    {M : Matrix (Fin 2) (Fin 2) v.F} (tr : M.trace = 0)
    (X : Matrix (Fin 2) (Fin 2) v.F) :
    ∃ Y g, ∃ s : v.F, v.Level m Y g ∧ X = Y.map v.red + s • (1 : Matrix (Fin 2) (Fin 2) v.F) ∧
      (M * Y.map v.red).trace = (M * X).trace := by
  let b := (⟨_,v.int⟩ : v.O) ^ (2*m+1)
  have rb : v.red b = 0 := by
    unfold b
    rw [map_pow,zero,zero_pow (Nat.succ_ne_zero _)]
  obtain ⟨Z,s,hZ,rfl,eq⟩ := subtract_scalar tr odd X
  obtain ⟨Y,hy,det⟩ := lift_traceless v.red v.onto units rb Z hZ
  let g : SL v.P := ⟨v.O.subtype.mapMatrix (1 + b • Y),by
    rw [← RingHom.map_det,det,map_one]⟩
  refine ⟨Y,g,s,?_,by rw [hy],by rw [hy,eq]⟩
  change v.O.subtype.mapMatrix (1 + b • Y) = _
  rw [map_add,map_one]
  rfl

end OddPlace
end
end ACSP.Balls
