import ACSP.RationalActionCoordinates
import ACSP.RationalTowerBasis

/-! # Restriction of scalars on polynomial functions -/
namespace ACSP.Arithmetic.Principal
open Module MvPolynomial
noncomputable section
variable {F G I : Type} [Field F] [NumberField F] (r : G → I → ℚ)

def rationalValuesOf (f : G → F) : Prop :=
  ∀ l : F →+ ℚ, ∃ P : MvPolynomial I ℚ, ∀ g, l (f g) = eval (r g) P

variable {r} {f h : G → F}

omit [NumberField F] in
theorem rationalValuesOf.add (hf : rationalValuesOf r f) (hh : rationalValuesOf r h) :
    rationalValuesOf r (f+h) := by
  intro l
  obtain ⟨P,hP⟩ := hf l
  obtain ⟨Q,hQ⟩ := hh l
  exact ⟨P+Q,fun g => by rw [Pi.add_apply,map_add,map_add,hP,hQ]⟩

theorem rationalValuesOf.mul (hf : rationalValuesOf r f) (hh : rationalValuesOf r h) :
    rationalValuesOf r (f*h) := by
  intro l
  let b := NumberField.integralBasis F
  choose P hP using fun i => hf (b.coord i).toAddMonoidHom
  choose Q hQ using fun i => hh (l.comp (AddMonoidHom.mulLeft (b i)))
  refine ⟨∑ i, P i * Q i,fun g => ?_⟩
  simp only [Pi.mul_apply,map_sum,map_mul,← hP,← hQ,AddMonoidHom.comp_apply,
    LinearMap.toAddMonoidHom_coe,Basis.coord_apply]
  conv_lhs => rw [← b.sum_repr (f g)]
  rw [Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mul_assoc,map_rat_smul,smul_eq_mul]
  rfl

def rationalSubalgebra (F : Type) [Field F] [NumberField F] (r : G → I → ℚ) :
    Subalgebra F (G → F) where
  carrier := {f | rationalValuesOf r f}
  add_mem' := fun hf hh => rationalValuesOf.add hf hh
  mul_mem' := fun hf hh => rationalValuesOf.mul hf hh
  algebraMap_mem' a l := ⟨C (l a),fun _ => (eval_C _).symm⟩

end
end ACSP.Arithmetic.Principal
