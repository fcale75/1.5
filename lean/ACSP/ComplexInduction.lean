import ACSP.SphericalChoice

/-! # Arithmetic roots of the normalized complex principal series

Evaluation at the identity extracts the upper triangular functional.
The factor Q in the first root cancels the inverse square root. -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
open QuadraticForms Weil HeightOneSpectrum
local notation "K₂" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
open OddDivision Picard
attribute [local instance] PrimeTopology.field PrimeTopology.charZero



open Arithmetic WithZero ClassSet.Neighbor SplitCoordinates IsLocalRing
variable {v : HeightOneSpectrum (𝓞 F)}
local notation "K" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "κ" => ResidueField (v.adicCompletionIntegers F)
local notation "G₂" => GL (Fin 2) (K)
local notation "Δ" => GeneralLinearGroup.det

variable {Z : LocalNorms (F := F) L}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] {τ : L.G v →* Y ≃ₗ[ℂ] Y}
    (M : Standard L v (N.n v))

def complexHalf (v : Pl) (s : ℂˣ) : (v.adicCompletion F)ˣ →* ℂˣ where
  toFun a := s ^ WithZero.log (Valued.v a.val)
  map_one' := by simp
  map_mul' a b := by
    rw [Units.val_mul,map_mul,WithZero.log_mul (Valued.v.ne_zero_iff.mpr a.ne_zero)
      (Valued.v.ne_zero_iff.mpr b.ne_zero),zpow_add]

def ComplexInduction (τ : L.G v →* Y ≃ₗ[ℂ] Y)
    (s : ℂˣ) (χ ξ : (v.adicCompletion F)ˣ →* ℂˣ) : Prop :=
  (∀ u : (v.adicCompletion F)ˣ, Valued.v u.val = 1 → χ u = 1 ∧ ξ u = 1) ∧
  ∃ f : Y →ₗ[ℂ] (GL (Fin 2) (v.adicCompletion F) → ℂ),
    Function.Injective f ∧
    (∀ h y g, f (τ (M.chart h) y) g = f y (g*h)) ∧
    ∀ (b : GL (Fin 2) (v.adicCompletion F)) (a d : (v.adicCompletion F)ˣ), b.val 1 0 = 0 → b.val 0 0 = a.val → b.val 1 1 = d.val →
      ∀ y g, f y (b*g) =
        ((complexHalf v s a * χ a).val * ((complexHalf v s d)⁻¹ * ξ d).val) * f y g

variable {s : ℂˣ} {χ ξ : (v.adicCompletion F)ˣ →* ℂˣ}

theorem ComplexInduction.roots [Nontrivial Y] (ind : ComplexInduction (N := N) M τ s χ ξ)
    (sq : s.val ^ 2 = (v.asIdeal.absNorm : ℂ))
    (a : (K)ˣ) (ha : Valued.v a.val = exp (-1 : ℤ)) :
    ∃ T : BorelTest M.chart.toMonoidHom τ,
      (v.asIdeal.absNorm : ℂ) * (T.α a).val = s.val * (χ a).val ∧
      (T.β a).val = s.val * (ξ a).val := by
  obtain ⟨_,f,inj,act,upper⟩ := ind
  let l : Y →ₗ[ℂ] ℂ := (LinearMap.proj 1).comp f
  have nz : l ≠ 0 := by
    intro zero
    obtain ⟨y,ny⟩ := exists_ne (0:Y)
    apply ny
    apply inj
    rw [map_zero]
    funext g
    have e : f (τ (M.chart g) y) 1 = 0 := DFunLike.congr_fun zero _
    rw [act,one_mul] at e
    exact e
  have half : complexHalf v s a = s⁻¹ := by simp [complexHalf,ha]
  refine ⟨⟨l,nz,complexHalf v s * χ,(complexHalf v s)⁻¹ * ξ,?_⟩,?_,?_⟩
  · intro g c d z hc hd x
    change f (τ (M.chart g) x) 1 = _ * f x 1
    rw [act,one_mul]
    simpa only [mul_one,MonoidHom.mul_apply,MonoidHom.inv_apply] using upper g c d z hc hd x 1
  · dsimp only
    rw [MonoidHom.mul_apply,half,Units.val_mul,Units.val_inv_eq_inv_val,← sq,pow_two,
      ← mul_assoc,mul_assoc s.val s.val,mul_inv_cancel₀ s.ne_zero,mul_one]
  · dsimp only
    rw [MonoidHom.mul_apply,MonoidHom.inv_apply,half,inv_inv,Units.val_mul]

end
end ACSP.LocalGroups
