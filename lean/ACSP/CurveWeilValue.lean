import ACSP.CurveWeilRatio

/-! # Identification of the finite commutator with the divisor formula -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {n : ℕ}

/-- A value computed with any auxiliary point and functions having
their only zeros at -u and -v. -/
def divisorValue (n : ℕ) (u v : Points k) (c : Additive kˣ) : Prop :=
  ∃ (P : Points k) (f g : Space k n), admissible u v P ∧
    singleZero f u ∧ singleZero g v ∧ ratio u v P f g = c.toMul.val

variable [IsAlgClosed k]

theorem value_iff {u v : Points k} (pos : 0 < n) (hu : n • u = 0) (hv : n • v = 0)
    (c : Additive kˣ) :
    divisorValue n u v c ↔ c = ((lifts k pos).level pos).pair u v := by
  let L := (lifts k pos).level pos
  have a : Moves u (L.op u) := (lifts k pos).moves pos hu
  have b : Moves v (L.op v) := (lifts k pos).moves pos hv
  constructor
  · rintro ⟨P,f,g,ok,sf,sg,e⟩
    exact Additive.toMul.injective (Units.ext (e.symm.trans (ratio_eq L hu hv a b ok sf sg)))
  · rintro rfl
    obtain ⟨P,ok⟩ := admissible_exists u v
    have sf : singleZero (L.op u (one k n)) u := fun Q => (a _ Q).trans (one_vanishes pos _)
    have sg : singleZero (L.op v (one k n)) v := fun Q => (b _ Q).trans (one_vanishes pos _)
    exact ⟨P,_,_,ok,sf,sg,ratio_eq L hu hv a b ok sf sg⟩

theorem value_unique {u v : Points k} (pos : 0 < n) (hu : n • u = 0) (hv : n • v = 0) :
    ∃! c : Additive kˣ, divisorValue n u v c :=
  ⟨_,(value_iff pos hu hv _).mpr rfl,fun _ h => (value_iff pos hu hv _).mp h⟩

theorem value_level {p : ℕ} [Fact p.Prime] (odd : Odd p)
    {u v : Points k} (hu : p^n • u = 0) (hv : p^n • v = 0) (c : Additive kˣ) :
    divisorValue (p^n) u v c ↔ c = ((polynomialSections k p odd).level n).pair u v :=
  value_iff (pow_pos odd.pos _) hu hv c

end
end ACSP.Inversion.HamiltonCurve.Pole
