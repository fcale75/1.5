import ACSP.CurvePowerSelected
import ACSP.CurvePowerComplement

/-! # The three inclusions on individual axes -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient.CurveMap
open Inversion HamiltonCurve ProjectivePair
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj Inversion.ProjectivePair.Cech
noncomputable section
open scoped Classical
variable {k I J : Type} [Field k] [CharP k 2] [DecidableEq I] [DecidableEq J] (i : I)

theorem selected_single (j : J) (x : Points k) :
    insertSelected i (Pi.single j x) = Pi.single (i,j) x := by
  funext ⟨a,b⟩
  by_cases h : a = i <;> simp [insertSelected,Pi.single_apply,h]

theorem other_single (j : J × {a : I // a ≠ i}) (x : Points k) :
    insertOther i (Pi.single j x) = Pi.single (j.2.val,j.1) x := by
  obtain ⟨u,⟨v,hv⟩⟩ := j
  funext ⟨a,b⟩
  by_cases h : a = i
  · subst a
    simp [insertOther,Ne.symm hv]
  simp [insertOther,Pi.single_apply,h,Subtype.mk.injEq,and_comm]

variable {E Y : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj Y]
    (p : I × J → (Y ⟶ E))
    (prod : IsLimit (Fan.mk (f := fun _ : I × J => E) Y p))

omit [CharP k 2] [GrpObj Y] in
theorem swap_projection (j : I × J) (l : J × I) :
    axis p prod l.swap ≫ p j = if l = j.swap then 𝟙 E else 1 := by
  have eq : axis p prod l.swap ≫ p j = if j = l.swap then 𝟙 E else 1 :=
    Fan.IsLimit.fac prod _ j
  rw [eq]
  simp [Prod.ext_iff,and_comm,eq_comm]

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient.CurveMap
