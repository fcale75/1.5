import ACSP.HurwitzAssemblePlanes

/-! # Pairs of commuting lifts with matching projective images -/
namespace ACSP.Hurwitz.FiniteModel.Blocks
open Matrix Sp
noncomputable section
variable {F k : Type} [Field F] [Field k]
local notation "L" => SpecialLinearGroup (Fin 2) F
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F
local notation "M₆" => Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F
local notation "Triple" => L × L × L
open ProductCohomology Inflation
open scoped Matrix

variable [Fintype F] {G X : Type} [Group G] [Group X] (C : CentralQuotient F G)
    (p : X →* G) (ζ : X)

omit [Fintype F] in
theorem central_square (g : L) : w F * w F * g = g * (w F * w F) := by
  have eq : (w F * w F).val = -1 := by
    change (w F).val * (w F).val = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [w,Matrix.mul_apply,Fin.sum_univ_two]
  apply Subtype.ext
  change (w F * w F).val * g.val = g.val * (w F * w F).val
  rw [eq,Matrix.neg_mul,Matrix.mul_neg,Matrix.one_mul,Matrix.mul_one]

omit [Fintype F] in
theorem central_signs (t : Triple) :
    firstSign * lastSign * t = t * (firstSign * lastSign) := by
  rcases t with ⟨a,b,c⟩
  simp [firstSign,lastSign,central_square]

def lifts : Subgroup (X × Triple) where
  carrier := {u | Commute ζ u.1 ∧ p u.1 = C.π (inclusion u.2)}
  one_mem' := ⟨Commute.one_right _,by simp⟩
  mul_mem' := by
    rintro u v ⟨hu,eu⟩ ⟨hv,ev⟩
    exact ⟨hu.mul_right hv,by simp only [Prod.fst_mul,Prod.snd_mul,map_mul,eu,ev]⟩
  inv_mem' := by
    rintro u ⟨hu,eu⟩
    exact ⟨hu.inv_right,by simp only [Prod.fst_inv,Prod.snd_inv,map_inv,eu]⟩

def toBlocks : lifts C p ζ →* Triple := (MonoidHom.snd _ _).comp (lifts C p ζ).subtype

def toSource : lifts C p ζ →* X := (MonoidHom.fst _ _).comp (lifts C p ζ).subtype

variable (hz : p ζ = C.π (inclusion (firstSign * lastSign)))

def doubleSign : lifts C p ζ := ⟨(ζ,firstSign*lastSign),Commute.refl ζ,hz⟩

include hz in
theorem central_lift (u : lifts C p ζ) :
    doubleSign C p ζ hz * u = u * doubleSign C p ζ hz :=
  Subtype.ext (Prod.ext u.property.1.eq (central_signs u.val.2))

end
end ACSP.Hurwitz.FiniteModel.Blocks
