import ACSP.DefiniteNorm
import ACSP.FiniteIdeles
import ACSP.GaloisFamily
import ACSP.MarkedExtension

/-! # The reduced norm on rational points and the finite sign -/
namespace ACSP.Hermitian.QuaternionModel
open ClassSet Hecke
open scoped NumberField NumberField.AdeleRing
noncomputable section
variable {F D : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D)

theorem nrd_ne_zero (x : Dˣ) : B.nrd x.val ≠ 0 := by
  intro h
  have e := B.nrd_scalar x.val
  rw [h,map_zero] at e
  exact mul_ne_zero x.ne_zero (star_ne_zero.mpr x.ne_zero) e.symm

theorem nrd_mul (x y : D) : B.nrd (x*y) = B.nrd x * B.nrd y := by
  apply (algebraMap F D).injective
  rw [nrd_scalar,map_mul,nrd_scalar,star_mul,mul_assoc x y,← mul_assoc y,
    ← B.nrd_scalar y,Algebra.commutes (B.nrd y) (star x),← mul_assoc]

def normUnits : Dˣ →* Fˣ where
  toFun x := Units.mk0 _ (B.nrd_ne_zero x)
  map_one' := Units.ext (by change B.nrd 1 = 1; simp [nrd])
  map_mul' x y := Units.ext (B.nrd_mul x.val y.val)

theorem positive_norm (definite : B.definite) (x : Dˣ) (σ : F →+* ℝ) :
    0 < σ (B.normUnits x).val :=
  lt_of_le_of_ne (B.nrd_nonneg definite _ _) (Ne.symm ((map_ne_zero σ).mpr (B.nrd_ne_zero x)))

theorem norm_units_iff (definite : B.definite) (norm : B.NormTheorem) (a : Fˣ) :
    a ∈ B.normUnits.range ↔ ∀ σ : F →+* ℝ, 0 < σ a.val := by
  constructor
  · rintro ⟨x,rfl⟩
    exact B.positive_norm definite x
  intro pos
  obtain ⟨x,h⟩ := norm a.val a.ne_zero pos
  have nz : x ≠ 0 := by
    rintro rfl
    apply a.ne_zero
    rw [← h]
    simp [nrd]
  exact ⟨Units.mk0 x nz,Units.ext h⟩

variable [NumberField F] {A T : Type} [Group A] [Group T]
    {ν : A →* 𝔸ᶠ[F]ˣ} {e : T →* A} {rat : Dˣ →* A}
    (ε : 𝔸ᶠ[F]ˣ →* C2)

def normSign (ν : A →* 𝔸ᶠ[F]ˣ) (ε : 𝔸ᶠ[F]ˣ →* C2) (x : A) : Bool := bit (ε (ν x))

theorem sign_of_norm (definite : B.definite)
    (compat : ∀ x, ν (rat x) = (FiniteIdeles.data F).δ (B.normUnits x))
    (ker : e.range = ν.ker)
    (pos : ∀ a : Fˣ, (∀ σ : F →+* ℝ, 0 < σ a.val) → ε ((FiniteIdeles.data F).δ a) = 1) :
    Sign e rat.range (normSign ν ε) where
  mul x y := by rw [normSign,map_mul,map_mul,bit_mul]; rfl
  rational := by
    rintro _ ⟨x,rfl⟩
    rw [normSign,compat,pos _ (B.positive_norm definite x)]
    decide
  normOne t := by
    have h : ν (e t) = 1 := MonoidHom.mem_ker.mp (ker ▸ (show e t ∈ e.range from ⟨_,rfl⟩))
    rw [normSign,h,map_one]
    decide

end
end ACSP.Hermitian.QuaternionModel
