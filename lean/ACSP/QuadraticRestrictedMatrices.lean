import ACSP.QuadraticAdeleGroup

/-! # Arbitrary restricted families of matrices in the local quadratic algebras -/
namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix NumberField IsDedekindDomain Shear
open scoped Matrix NumberField.AdeleRing TensorProduct
noncomputable section

open Local
variable {F : Type} [Field F] [NumberField F] {a : F}
local notation "E" => QuadraticAlgebra F a 0
local notation "A" => 𝔸ᶠ[F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "P" => HeightOneSpectrum (𝓞 ℚ)
local notation "α" => algebraMap F 𝔸ᶠ[F] a
local notation "D" => QuadraticAlgebra 𝔸ᶠ[F] (algebraMap F 𝔸ᶠ[F] a) 0
variable (v : HeightOneSpectrum (𝓞 F))
local notation "L" => v.adicCompletion F
local notation "i" => algebraMap F (v.adicCompletion F)
local notation "Q" => QuadraticAlgebra (v.adicCompletion F) (algebraMap F (v.adicCompletion F) a) 0
open Filter

abbrev Coeff (v : HeightOneSpectrum (𝓞 F)) (a : F) :=
  QuadraticAlgebra (v.adicCompletion F) (algebraMap F (v.adicCompletion F) a) 0

def atPlace (v : Pl) (a : F) : Mat (QuadraticAlgebra 𝔸ᶠ[F] (algebraMap F 𝔸ᶠ[F] a) 0) →+*
    Mat (Coeff v a) :=
  (extend (algebraMap F 𝔸ᶠ[F] a) (evalAt v)).mapMatrix

def integralEntries (v : Pl) (X : Mat (Coeff v a)) : Prop :=
  ∀ j k, (X j k).re ∈ v.adicCompletionIntegers F ∧ (X j k).im ∈ v.adicCompletionIntegers F

theorem atPlace_ext {X Y : Mat (D)} (h : ∀ v : Pl, atPlace v a X = atPlace v a Y) : X = Y := by
  apply Matrix.ext
  intro j k
  apply QuadraticAlgebra.ext
  · exact FiniteAdeleRing.ext F fun w => congrArg (fun Z => (Z j k).re) (h w)
  exact FiniteAdeleRing.ext F fun w => congrArg (fun Z => (Z j k).im) (h w)

theorem atPlace_integral (X : Mat (D)) :
    ∀ᶠ w : Pl in cofinite, integralEntries w (atPlace w a X) :=
  eventually_all.mpr fun j => eventually_all.mpr fun k =>
    (X j k).re.property.and (X j k).im.property

theorem atPlace_assemble (X : ∀ w : Pl, Mat (Coeff w a))
    (h : ∀ᶠ w in cofinite, integralEntries w (X w)) :
    ∃ Y : Mat (D), ∀ w, atPlace w a Y = X w := by
  let r (j k : Fin 3) : A := RestrictedProduct.mk (fun w => (X w j k).re)
    (h.mono fun _ e => (e j k).1)
  let s (j k : Fin 3) : A := RestrictedProduct.mk (fun w => (X w j k).im)
    (h.mono fun _ e => (e j k).2)
  exact ⟨Matrix.of fun j k => ⟨r j k,s j k⟩,fun _ => Matrix.ext fun _ _ =>
    QuadraticAlgebra.ext rfl rfl⟩

abbrev LocalMatrices (a : F) := ∀ w : HeightOneSpectrum (𝓞 F), GL (Fin 3) (Coeff w a)

def Restricted (g : LocalMatrices a) : Prop :=
  ∀ᶠ w in cofinite, integralEntries w (g w).val ∧ integralEntries w ((g w)⁻¹).val

theorem evalMatrix_restricted (x : Raw a) : Restricted (fun w => evalMatrix w a x) :=
  (atPlace_integral x.2.val).and (atPlace_integral (x.2⁻¹).val)

theorem raw_ext {x y : Raw a} (m : x.1 = y.1)
    (h : ∀ w : Pl, evalMatrix w a x = evalMatrix w a y) : x = y :=
  Prod.ext m (Units.ext (atPlace_ext fun w => congrArg Units.val (h w)))

theorem evalMatrix_assemble (m : 𝔸ᶠ[ℚ]ˣ) (g : LocalMatrices a) (h : Restricted g) :
    ∃ x : Raw a, x.1 = m ∧ ∀ w, evalMatrix w a x = g w := by
  obtain ⟨X,hx⟩ := atPlace_assemble (fun w => (g w).val) (h.mono fun _ e => e.1)
  obtain ⟨Y,hy⟩ := atPlace_assemble (fun w => ((g w)⁻¹).val) (h.mono fun _ e => e.2)
  have xy : X * Y = 1 := by
    apply atPlace_ext
    intro w
    rw [map_mul,hx,hy,map_one,Units.mul_inv]
  have yx : Y * X = 1 := by
    apply atPlace_ext
    intro w
    rw [map_mul,hx,hy,map_one,Units.inv_mul]
  exact ⟨(m,⟨X,Y,xy,yx⟩),rfl,fun w => Units.ext (hx w)⟩

end
end ACSP.Picard.Sim.Away.Quadratic
