import ACSP.PrimeProductCommutes
import ACSP.DihedralInfinitesimalPower
import ACSP.DihedralKernelLength

/-! # Multiplication by an integer invertible in the field

Two lifts with the same multiple differ by infinitesimal torsion.
This proves formal unramifiedness. Properness then gives finiteness.
-/
namespace ACSP.Inversion.PrimeProduct
open AlgebraicGeometry CategoryTheory MonObj MonoidalCategory CartesianMonoidalCategory
open ACSP.TwoLines.FiniteKernel ProjectivePair.Cech LocalFrameMap
noncomputable section
variable {k : Type} [Field k] (X : Over (Spec (CommRingCat.of k))) [GrpObj X]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
set_option maxHeartbeats 2600000

theorem unramified_power [IsCommMonObj X] {n : ℕ} (unit : (n : k) ≠ 0) :
    FormallyUnramified ((𝟙 X)^n).left := by
  apply FormallyUnramified.of_hom_ext
  intro R S φ sur sq f g eq same
  let I := RingHom.ker φ.hom
  let e := RingHom.quotientKerEquivOfSurjective (f := φ.hom) sur
  have inv : φ ≫ CommRingCat.ofHom e.symm.toRingHom = CommRingCat.ofHom (Ideal.Quotient.mk I) := by
    ext a
    exact e.symm_apply_apply (Ideal.Quotient.mk I a)
  have red : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ f =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ g := by
    rw [← inv,Spec.map_comp,Category.assoc,Category.assoc,eq]
  let := (Spec.preimage (f ≫ X.hom)).hom.toAlgebra
  have base_f : f ≫ X.hom = (base k R).hom := (Spec.map_preimage _).symm
  have base_g : g ≫ X.hom = (base k R).hom := by
    rw [← base_f,← Over.w ((𝟙 X)^n),← Category.assoc,← Category.assoc,← same]
  let x : base k R ⟶ X := Over.homMk f base_f
  let y : base k R ⟶ X := Over.homMk g base_g
  let z := change (Ideal.Quotient.mkₐ k I)
  have e₁ : z ≫ x = z ≫ y := by ext1; exact red
  have e₂ : x ≫ (𝟙 X)^n = y ≫ (𝟙 X)^n := by ext1; exact same
  rw [comp_pow,comp_pow,Category.comp_id,Category.comp_id] at e₂
  have h : x * y⁻¹ = 1 := by
    apply SquareZero.kernel_no_torsion I sq _ _ unit
    · rw [mul_pow,inv_pow,e₂,mul_inv_cancel]
    · rw [comp_mul,GrpObj.comp_inv,e₁,mul_inv_cancel]
  exact congrArg Over.Hom.left (mul_inv_eq_one.mp h)

theorem finite_power [IsCommMonObj X] [IsProper X.hom] {n : ℕ} (unit : (n : k) ≠ 0) :
    IsFinite ((𝟙 X)^n).left := by
  let f := ((𝟙 X)^n).left
  have : IsProper f := over_proper _
  have : FormallyUnramified f := unramified_power X unit
  suffices LocallyQuasiFinite f from IsFinite.of_isProper_of_locallyQuasiFinite f
  constructor
  intro U hU V hV e
  let _ := (f.appLE U V e).hom.toAlgebra
  have : Algebra.FiniteType Γ(X.left,U) Γ(X.left,V) := f.finiteType_appLE hU hV e
  have : Algebra.FormallyUnramified Γ(X.left,U) Γ(X.left,V) := f.formallyUnramified_appLE hU hV e
  exact inferInstanceAs (Algebra.QuasiFinite Γ(X.left,U) Γ(X.left,V))

theorem finite_torsion [IsAlgClosed k] [IsProper X.hom] [IsCommMonObj X]
    {n : ℕ} (unit : (n : k) ≠ 0) : Finite {x : pt ⟶ X // x^n = 1} := by
  have := finite_power X unit
  have := power_hom (X := X) n
  have := finite_point_kernel ((𝟙 X)^n)
  let incl : {x : pt ⟶ X // x^n = 1} → (onPoints ((𝟙 X)^n)).ker := fun x =>
    ⟨x.val,by
      change x.val ≫ (𝟙 X)^n = 1
      rw [comp_pow,Category.comp_id,x.property]⟩
  exact Finite.of_injective incl fun _ _ h => Subtype.ext (congrArg (fun a : (onPoints ((𝟙 X)^n)).ker => a.val) h)

end
end ACSP.Inversion.PrimeProduct
