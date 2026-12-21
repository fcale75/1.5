import ACSP.CurveWeilFunctions

/-! # The value formula for the Weil pairing -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {n : ℕ}

def admissible (u v P : Points k) : Prop :=
  P ≠ 0 ∧ P+u ≠ 0 ∧ P+v ≠ 0 ∧ P+u+v ≠ 0

def ratio (u v P : Points k) (f g : Space k n) :=
  (atPoint f P * atPoint g (P+u)) / (atPoint g P * atPoint f (P+v))

variable [IsAlgClosed k]

theorem admissible_exists (u v : Points k) : ∃ P, admissible u v P := by
  choose y h using (all_x (k := k))
  let f : k → Points k := fun x => .some x (y x) (h x)
  have inj : Function.Injective f := fun x z e => (Point.some.inj e).1
  have : Infinite (Points k) := Infinite.of_injective f inj
  obtain ⟨P,hP⟩ := Infinite.exists_notMem_finset ({0,-u,-v,-(u+v)} : Finset (Points k))
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hP
  exact ⟨P,hP.1,fun e => hP.2.1 (eq_neg_of_add_eq_zero_left e),
    fun e => hP.2.2.1 (eq_neg_of_add_eq_zero_left e),
    fun e => hP.2.2.2 (eq_neg_of_add_eq_zero_left ((add_assoc _ _ _).symm.trans e))⟩

theorem ratio_eq (L : Translations k (Space k n) n)
    {u v P : Points k} (hu : n • u = 0) (hv : n • v = 0)
    (a : Moves u (L.op u)) (b : Moves v (L.op v)) (ok : admissible u v P)
    {f g : Space k n} (sf : singleZero f u) (sg : singleZero g v) :
    ratio u v P f g = (L.pair u v).toMul.val := by
  have vu : P+v+u ≠ 0 := by rw [add_right_comm]; exact ok.2.2.2
  have ng : atPoint g P ≠ 0 := by rw [Ne,at_zero_iff _ ok.1,sg]; exact ok.2.2.1
  have nf : atPoint f (P+v) ≠ 0 := by rw [Ne,at_zero_iff _ ok.2.2.1,sf]; exact vu
  rw [ratio,div_eq_iff (mul_ne_zero ng nf)]
  obtain ⟨c,rfl⟩ := single_multiple a sf
  obtain ⟨d,rfl⟩ := single_multiple b sg
  have e := congrArg (fun z => atPoint z P) (L.law hu hv (one k n))
  rw [at_scaled,at_move a ok.1 ok.2.1,at_move b ok.1 ok.2.2.1] at e
  simp only [at_scaled]
  linear_combination c.val * d.val * e

end
end ACSP.Inversion.HamiltonCurve.Pole
