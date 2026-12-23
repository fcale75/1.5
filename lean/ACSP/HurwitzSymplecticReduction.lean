import ACSP.HurwitzArithmeticWords

/-! # The reduction takes values in the symplectic group -/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
variable {F : Type} [Field F]
local notation "M₂" => Matrix (Fin 2) (Fin 2) F
local notation "I₆" => Fin 3 ⊕ Fin 3
local notation "M₆" => Matrix I₆ I₆ F
local notation "M₀" => Matrix (Fin 3) (Fin 3) order
open FiniteModel Words Sp
open Sp.Parameter
local notation "J₃" => GroupSp (Fin 3) F

namespace Splitting
variable (S : Splitting F)

def isSymplectic : Subgroup Linear where
  carrier := {g | ∃ a : J₃, S.six g = a.val}
  one_mem' := ⟨1,map_one _⟩
  mul_mem' := by
    rintro x y ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u*v,by rw [map_mul,hu,hv]; rfl⟩
  inv_mem' := by
    rintro x ⟨u,hu⟩
    have left : S.six x⁻¹ * S.six x = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
    have right : S.six x * (u⁻¹).val = 1 := by
      rw [hu]
      exact congrArg Subtype.val (mul_inv_cancel u)
    exact ⟨u⁻¹,by rw [← mul_one (S.six x⁻¹),← right,← mul_assoc,left,one_mul]⟩

variable (images : Gen → GroupSp (Fin 3) F) (red : ∀ w, S.six (generatorLift w) = (images w).val)
include images red

theorem symplectic (g : Linear) : S.six g ∈ Matrix.symplecticGroup (Fin 3) F := by
  have sg : signs ≤ S.isSymplectic := by
    intro x hx
    rcases S.six_sign hx with h|h
    · exact ⟨1,h⟩
    exact ⟨negation,h.trans negation_val.symm⟩
  obtain ⟨u,hu⟩ := linear_generation S.isSymplectic sg (fun w => ⟨images w,red w⟩) g
  rw [hu]
  exact u.property

def onLinear : Linear →* J₃ where
  toFun g := ⟨S.six g,S.symplectic images red g⟩
  map_one' := Subtype.ext (map_one S.six)
  map_mul' x y := Subtype.ext (map_mul S.six x y)

theorem on_generator (w : Gen) : S.onLinear images red (generatorLift w) = images w :=
  Subtype.ext (red w)

variable {G : Type} [Group G] [Fintype F] (C : CentralQuotient F G)

def onProjective : Projective →* G :=
  QuotientGroup.lift signs (C.π.comp (S.onLinear images red)) (by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    apply (C.ker _).mpr
    rcases S.six_sign hx with h|h
    · exact .inl (Subtype.ext h)
    exact .inr (Subtype.ext (h.trans negation_val.symm)))

def onWords : H →* G := (S.onProjective images red C).comp wordMap

theorem on_words_generator (w : Gen) :
    S.onWords images red C (PresentedGroup.of w) = C.π (images w) := by
  rw [onWords,MonoidHom.comp_apply,word_generator]
  change C.π (S.onLinear images red (generatorLift w)) = _
  rw [on_generator]

end Splitting

end
end ACSP.Hurwitz.Arithmetic
