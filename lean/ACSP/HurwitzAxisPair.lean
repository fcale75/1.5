import ACSP.HurwitzAxisEvaluation

/-!
# The Fourier difference of the point mass in the other model

Over the field of three elements the two nonzero points of an
axis form one sign orbit. Thus the Fourier difference is the
symmetrization of a single point mass.
-/
namespace ACSP.Hurwitz.FixedLine
open Module Inflation
noncomputable section
variable {k G : Type} [Field k] [Group G]
local notation "F" => ZMod 3
variable (ψ : F → kˣ) (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (nt : ∃ t, ψ t ≠ 1)


include add in
theorem axis_pair (i : Fin 3) :
    partialFourier ψ i (delta F k) - delta F k =
      symmetrize F k (Pi.single (axisPoint i) 1) := by
  classical
  have z : ψ 0 = 1 := mul_left_cancel (a := ψ 0) (by rw [← add,zero_add,mul_one])
  have h (t : F) : Function.update (0 : Space F) i t = 0 ↔ t = 0 := by
    constructor
    · intro eq
      simpa using congrFun eq i
    · rintro rfl
      exact Function.update_eq_self _ _
  have flip : Function.update (0 : Space F) i (-1) = -axisPoint i := by
    funext j
    by_cases e : j = i <;> simp [axisPoint,e]
  funext x
  change partialFourier ψ i (delta F k) x - delta F k x =
    (Pi.single (axisPoint i) (1 : k) : Functions F k) x + (Pi.single (axisPoint i) 1 : Functions F k) (-x)
  by_cases onAxis : ∃ t, x = Function.update (0 : Space F) i t
  · obtain ⟨t,rfl⟩ := onAxis
    have a : Function.update (0 : Space F) i t = axisPoint i ↔ t = 1 := by
      exact ⟨fun e => by simpa [axisPoint] using congrFun e i,by rintro rfl; rfl⟩
    have b : -Function.update (0 : Space F) i t = axisPoint i ↔ t = -1 := by
      rw [neg_eq_iff_eq_neg,← flip]
      exact ⟨fun e => by simpa using congrFun e i,by rintro rfl; rfl⟩
    simp only [Pi.single_apply,a,b,partialFourier,Residue.fourier,Function.update_idem,
      Function.update_self,delta,h]
    have all : ∀ t : F, t = 0 ∨ t = 1 ∨ t = -1 := by decide
    rcases all t with rfl|rfl|rfl <;> simp [z,show (1 : F) ≠ -1 by decide,show (-1 : F) ≠ 1 by decide]
  have away (t : F) : Function.update x i t ≠ 0 := by
    intro eq
    apply onAxis
    exact ⟨x i,by rw [← eq,Function.update_idem,Function.update_eq_self]⟩
  have nx : x ≠ 0 := fun e => away (x i) (by rw [Function.update_eq_self,e])
  have a : x ≠ axisPoint i := fun e => onAxis ⟨1,e⟩
  have b : -x ≠ axisPoint i := fun e => onAxis ⟨-1,(neg_eq_iff_eq_neg.mp e).trans flip.symm⟩
  simp [partialFourier,Residue.fourier,delta,away,nx,a,b]

end
end ACSP.Hurwitz.FixedLine
