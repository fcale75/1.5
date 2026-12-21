import ACSP.HeckeNormal

/-!
# The invariant weighted sum on the class set

The adjoint takes the constant function to a constant. Evaluating also
on the constant function shows that a double coset and its inverse
have equal degree. Extend the weighted identity from ℚ to any field
of characteristic zero by testing on the point masses.
-/
namespace ACSP.ClassSet
open DoubleCoset
noncomputable section
variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    {U Γ : Subgroup A} (q : HeckePlace U) {K : Type} [Field K] [CharZero K]

theorem HeckePlace.positive : 0 < q.S.card := by
  apply Finset.card_pos.mpr
  obtain ⟨d,⟨h,_⟩,_⟩ := q.unique q.element (mem_doubleCoset.mpr ⟨1,U.one_mem,1,U.one_mem,by simp⟩)
  exact ⟨d,h⟩

variable [Fintype (Classes Γ U)]

omit [TopologicalSpace A] [IsTopologicalGroup A] in
def mass (K : Type) [Field K] [CharZero K] (Γ U : Subgroup A) [Fintype (Classes Γ U)] :
    (Classes Γ U → K) →ₗ[K] K where
  toFun f := ∑ c, (classWeight Γ U c : K) * f c
  map_add' _ _ := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' k f := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

namespace HeckePlace
include q in
theorem mass_pos : 0 < mass ℚ Γ U 1 := by
  let _ : Nonempty (Classes Γ U) := ⟨DoubleCoset.mk Γ U 1⟩
  change 0 < ∑ c, (classWeight Γ U c : ℚ) * (1 : Classes Γ U → ℚ) c
  simpa using (Finset.sum_pos (fun c _ => q.weight_pos (Γ := Γ) c) Finset.univ_nonempty)

include q in
theorem mass_ne : mass K Γ U 1 ≠ 0 := by
  have e : mass K Γ U 1 = ↑(mass ℚ Γ U 1) := by simp [mass]
  rw [e,Rat.cast_ne_zero]
  exact (q.mass_pos (Γ := Γ)).ne'

omit [Fintype (Classes Γ U)] in
theorem one_apply (i : Classes Γ U) :
    hecke ℚ Γ U q.S 1 i = q.S.card := by
  rw [← out_eq' i,hecke_apply q.representatives]
  simp

theorem sum_opposite (sq : SquareFactors Γ) (f : Classes Γ U → ℚ) :
    mass ℚ Γ U (hecke ℚ Γ U q.S f) = q.opposite.S.card * mass ℚ Γ U f := by
  have h := q.adjoint sq f 1
  simp only [Weighted.pair,Pi.one_apply,mul_one,q.opposite.one_apply] at h
  simp only [mass,LinearMap.coe_mk,AddHom.coe_mk,Rat.cast_id,Finset.mul_sum]
  rw [h]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem mass_hecke (sq : SquareFactors Γ) (f : Classes Γ U → K) :
    mass K Γ U (hecke K Γ U q.S f) = q.S.card * mass K Γ U f := by
  classical
  have deg : (q.S.card : ℚ) = q.opposite.S.card := by
    apply mul_right_cancel₀ (q.mass_pos (Γ := Γ)).ne'
    rw [← q.sum_opposite sq]
    simp [mass,q.one_apply,mul_comm]
    rw [Finset.sum_mul]
  suffices e : (mass K Γ U).comp (hecke K Γ U q.S) = (q.S.card : K) • mass K Γ U from
    DFunLike.congr_fun e f
  apply LinearMap.pi_ext'
  intro i
  apply LinearMap.ext_ring
  change mass K Γ U (hecke K Γ U q.S (Pi.single i 1)) =
    (q.S.card : K) * mass K Γ U (Pi.single i 1)
  have h := q.sum_opposite sq (Pi.single i 1)
  rw [← deg] at h
  have e := congrArg (fun x : ℚ => (x : K)) h
  simpa [mass,hecke,Pi.single_apply,apply_ite Rat.cast] using e

end HeckePlace
end
end ACSP.ClassSet
