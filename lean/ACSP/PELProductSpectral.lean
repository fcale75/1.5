import ACSP.OddPELSpectral
import ACSP.IntegralSplitting
import ACSP.SpectralAdelic

/-! # Product of the two PEL factors with its rational diagonal -/
namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix NumberField IsDedekindDomain Shear Geometric
open scoped Matrix NumberField.AdeleRing TensorProduct
noncomputable section
variable {F : Type} [Field F] [NumberField F] {a : F}
    [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
open Local NegativeLines
local notation "S" => 𝔸ᶠ[ℚ]
local notation "A" => 𝔸ᶠ[F]
local notation "T" => 𝔸ᶠ[ℚ] ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "P" => HeightOneSpectrum (𝓞 ℚ)
local notation "D" => QuadraticAlgebra 𝔸ᶠ[F] (algebraMap F 𝔸ᶠ[F] a) 0
local notation "U" => GL (Fin 3) (T)
variable (c : AdelicBase F) (d : Fin 3 → Fˣ)
variable (v : HeightOneSpectrum (𝓞 F))
local notation "i" => algebraMap F (v.adicCompletion F)
variable (t : ℕ)
local notation "H" => diagonalForm a d

open Ball DoubleCosets Topology Auxiliary
attribute [local instance] hausdorff disconnected_space
variable (hc : IsInducing c.equiv)

variable [Fact t.Prime] {I k : Type} [Fintype I] [Field k]

local notation "J" => F →ₐ[ℚ] ℚ_[t]
local notation "G" => groupOver ℚ_[t] a d
local notation "R" => pelAway c d t a
local notation "L" => GroupAt ℚ_[t] (J)
set_option maxHeartbeats 2500000

def rationalLocal (st : SplitAt E t) : GU (H) →* (G) where
  toFun x := ⟨extendPair ℚ_[t] x.val,groupOver_field d st.count x⟩
  map_one' := by
    apply Subtype.ext
    change extendPair ℚ_[t] ((1,1) : Pairs E) = (1,1)
    simp [extendPair]
  map_mul' x y := by
    apply Subtype.ext
    change extendPair ℚ_[t] (x.val * y.val) = extendPair ℚ_[t] x.val * extendPair ℚ_[t] y.val
    simp [extendPair]

def pelProduct (φ : groupOver ℚ_[t] a d ≃ₜ* GroupAt ℚ_[t] (J)) :
    ((R) × (G)) ≃ₜ* ((R) × (L)) :=
  ⟨(MulEquiv.refl _).prodCongr φ.toMulEquiv,continuous_id.prodMap φ.continuous,
    continuous_id.prodMap φ.symm.continuous⟩

theorem pelProduct_rational (st : SplitAt E t) (τ : (J) → E →+* ℚ_[t])
    (φ : groupOver ℚ_[t] a d ≃ₜ* GroupAt ℚ_[t] (J)) (hφ : IntegralSplitting d st τ φ)
    (x : GU (H)) :
    pelProduct c d t φ (((pelDiagonal c d t a).prod (rationalLocal d t st)) x) =
      ((pelDiagonal c d t a).prod ((atSplit τ (fun _ => 1)).comp (GU (H)).subtype)) x := by
  obtain ⟨e,eq,_,_,rat,_⟩ := hφ
  obtain ⟨h,hx⟩ := rat x
  rw [eq] at hx
  exact Prod.ext rfl hx

def pelProductSpectral (hc : IsInducing c.equiv) (C : ParabolicCenter t (J) k)
    (st : SplitAt E t) (τ : (J) → E →+* ℚ_[t]) (Y : Domain (GU (H)))
    (φ : groupOver ℚ_[t] a d ≃ₜ* GroupAt ℚ_[t] (J)) (hφ : IntegralSplitting d st τ φ) : Prop :=
  let _ : IsTopologicalGroup (pelAway c d t a) :=
    (pelTower (a := a) c d t hc).toHomeomorph.isInducing.isTopologicalGroup
      (pelTower c d t hc (a := a))
  spectralAdelic (pelProduct c d t φ) C (pelProduct_rational c d t st τ φ hφ) Y.D

theorem pelProductSpectral.split (C : ParabolicCenter t (J) k)
    (st : SplitAt E t) (τ : (J) → E →+* ℚ_[t]) (Y : Domain (GU (H)))
    (φ : groupOver ℚ_[t] a d ≃ₜ* GroupAt ℚ_[t] (J)) (hφ : IntegralSplitting d st τ φ)
    (van : pelProductSpectral c d t hc C st τ Y φ hφ) :
    pelSpectral c d t hc C τ Y := by
  let _ : IsTopologicalGroup (pelAway c d t a) :=
    (pelTower (a := a) c d t hc).toHomeomorph.isInducing.isTopologicalGroup
      (pelTower c d t hc (a := a))
  exact spectralAdelic.split (pelProduct c d t φ) (pelProduct_rational c d t st τ φ hφ) C van

end
end ACSP.Picard.Sim.Away.Quadratic

