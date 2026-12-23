import ACSP.HurwitzShearSupport

/-!
# Propagation along a coordinate line

If the line meets the sign orbit of x only at x, the Fourier
transform of its characteristic function is nonzero along the line.
This applies at the origin and whenever another coordinate is nonzero.
-/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]


open Weil
variable (C : CentralQuotient F G) (D : Formulas F k)
    (U : Submodule k (Y F k)) (st : Stable (evenAction C D) U)

open Function

def orbit (k : Type) [Field k] [CharP k 2] [DecidableEq F] (x : Space F) : Y F k :=
  ⟨fun y => if y = x ∨ y = -x then 1 else 0,by
    apply (even_iff _).mpr
    intro y
    simp only [neg_eq_iff_eq_neg,neg_neg,or_comm]⟩

include st in
theorem isolate [DecidableEq F] (x : Space F) (hx : Hits U x) : orbit k x ∈ U := by
  apply patch C D U st
  intro y hy
  by_cases h : y = x ∨ y = -x
  · rcases h with rfl|rfl
    · exact hx
    obtain ⟨f,hf,nz⟩ := hx
    exact ⟨f,hf,by rw [← (even_iff _).mp f.property x]; exact nz⟩
  exact (hy (ite_eq_right h)).elim

include st in
theorem line (x : Space F) (hx : Hits U x) (j : Fin 3)
    (unique : ∀ t, update x j t = -x → t = x j) (b : F) :
    Hits U (update x j b) := by
  classical
  refine ⟨_,st (C.π (exchange F j)) _ (isolate C D U st x hx),?_⟩
  rw [even_apply,D.fourier,partialFourier,Residue.fourier,
    Finset.sum_eq_single (x j)]
  · simp only [update_idem,update_eq_self,smul_eq_mul]
    have h : (orbit k x).val x = 1 := ite_eq_left (.inl rfl)
    rw [h,mul_one]
    exact Units.ne_zero _
  · intro t _ ht
    have e : ¬ (update x j t = x ∨ update x j t = -x) := by
      rintro (h|h)
      · exact ht (by simpa using congrFun h j)
      exact ht (unique t h)
    have h : (orbit k x).val (update x j t) = 0 := ite_eq_right e
    rw [update_idem,h,smul_zero]
  simp

include st in
theorem from_zero (hz : Hits U 0) (j : Fin 3) (b : F) :
    Hits U (update 0 j b) := by
  apply line C D U st 0 hz j _ b
  intro t ht
  simpa using congrFun ht j

include st in
theorem change_entry (x : Space F) (hx : Hits U x) (i j : Fin 3)
    (hi : x i ≠ 0) (ij : i ≠ j) (b : F) : Hits U (update x j b) := by
  apply line C D U st x hx j _ b
  intro t ht
  have e : x i = -x i := by simpa only [update_of_ne ij,Pi.neg_apply] using congrFun ht i
  exact (mul_ne_zero C.two hi (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp e)).elim


end
end ACSP.Hurwitz.FiniteModel
