import ACSP.NormIndex
import Mathlib.Algebra.QuadraticAlgebra.Basic
import ACSP.CommonQuadraticValue

/-! # Binary norms as a subgroup of the square classes -/
namespace ACSP.QuadraticForms
noncomputable section

open SquareClasses
variable {F L : Type} [Field F] [Field L]

abbrev Classes (F : Type) [Field F] := Fˣ ⧸ (powMonoidHom 2 : Fˣ →* Fˣ).range

def onClasses (f : Fˣ →* Lˣ) : Classes F →* Classes L :=
  QuotientGroup.lift _ ((squareClass L).comp f) (by
    rintro _ ⟨x,rfl⟩
    change squareClass L (f (x^2)) = 1
    rw [map_pow,map_pow,squareClass_sq])

theorem onClasses_apply (f : Fˣ →* Lˣ) (x : Fˣ) :
    onClasses f (squareClass F x) = squareClass L (f x) := rfl

theorem class_one (x : Fˣ) : squareClass F x = 1 ↔ IsSquare x.val := by
  rw [isSquare_iff_exists_sq]
  refine ⟨fun h => ?_,fun ⟨y,e⟩ => ?_⟩
  · obtain ⟨y,hy⟩ := (QuotientGroup.eq_one_iff _).mp h
    exact ⟨y.val,by rw [← hy]; change (↑(y^2) : F) = y.val^2; rw [sq,sq]; rfl⟩
  · have ne : y ≠ 0 := fun z => x.ne_zero (by rw [e,z]; simp)
    exact (QuotientGroup.eq_one_iff _).mpr ⟨Units.mk0 y ne,Units.ext
      (by change (↑((Units.mk0 y ne)^2) : F) = x.val; rw [e,sq,sq]; rfl)⟩

def binaryGroup (d : F) : Subgroup Fˣ :=
  (Units.map (QuadraticAlgebra.norm : QuadraticAlgebra F d 0 →* F)).range

theorem binary_mem (d : F) (x : Fˣ) :
    x ∈ binaryGroup d ↔ ∃ r s : F, r^2 - d*s^2 = x.val := by
  have form (z : QuadraticAlgebra F d 0) :
      QuadraticAlgebra.norm z = z.re^2 - d*z.im^2 := by
    simp [QuadraticAlgebra.norm_def,pow_two,mul_assoc]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z.val.re,z.val.im,(form _).symm⟩
  · rintro ⟨r,s,h⟩
    let z : QuadraticAlgebra F d 0 := ⟨r,s⟩
    have e := (form z).trans h
    have u : IsUnit z := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (e.symm ▸ x.isUnit)
    exact ⟨u.unit,Units.ext e⟩

def binaryClasses (d : F) : Subgroup (Classes F) :=
  (binaryGroup d).map (squareClass F)

theorem binary_class_mem (d : F) (x : Fˣ) :
    squareClass F x ∈ binaryClasses d ↔ x ∈ binaryGroup d := by
  refine ⟨?_,fun h => ⟨x,h,rfl⟩⟩
  rintro ⟨y,hy,e⟩
  have sq : IsSquare (y⁻¹*x).val := (class_one _).mp (by rw [map_mul,map_inv,e,inv_mul_cancel])
  obtain ⟨s,hs⟩ := (isSquare_iff_exists_sq _).mp sq
  have h : y⁻¹*x ∈ binaryGroup d :=
    (binary_mem d _).mpr ⟨s,0,by simp [hs]⟩
  exact ((binaryGroup d).mul_mem_cancel_left ((binaryGroup d).inv_mem hy)).mp h

def fieldClasses (f : F →+* L) := onClasses (Units.map f.toMonoidHom)

theorem binary_map (f : F →+* L) (d : F) :
    binaryClasses d ≤ (binaryClasses (f d)).comap (fieldClasses f) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨r,s,h⟩ := (binary_mem d x).mp hx
  refine (binary_class_mem (f d) (Units.map f.toMonoidHom x)).mpr
    ((binary_mem _ _).mpr ⟨f r,f s,?_⟩)
  change _ = f x.val
  simpa only [map_sub,map_mul,map_pow] using congrArg f h

end
end ACSP.QuadraticForms

