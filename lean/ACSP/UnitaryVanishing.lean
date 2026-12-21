import ACSP.SurfaceTheorem
import ACSP.QuadraticCM
import ACSP.SplitQuadratic
import ACSP.FrameSignature

/-!
# The surface input stated independently of the quaternion algebra

The field is CM, the distinguished real signature is (2,1), the
others are definite, and the prime is completely split in the CM
field. Only ordinary cohomology in degree one is used.
-/
namespace ACSP.Picard
open NumberField Auxiliary Matrix Hermitian Hermitian.QuaternionModel Arithmetic
noncomputable section
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} [IsTotallyReal F] {σ : F →+* ℝ}

section
variable (a : F) [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E

/-- The spectral comparison for diagonal Hermitian forms of the indicated
signatures at completely split primes in the CM field. -/
def UnitaryVanishing (σ : F →+* ℝ) : Prop :=
  IsCMField E → ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ b : ℕ,
    ∀ (t : ℕ) [Fact t.Prime], b < t → 3 < t → ℓ ≠ t → SplitAt E t →
    ∀ (d : Fin 3 → Fˣ), σ (d 0).val < 0 →
    (∀ i, i ≠ 0 → 0 < σ (d i).val) →
    (∀ ν : F →+* ℝ, ν ≠ σ → ∀ i, 0 < ν (d i).val) →
    ∀ (τ : (F →ₐ[ℚ] ℚ_[t]) → E →+* ℚ_[t]),
    (∀ i (x : F), τ i (algebraMap F E x) = i x) →
      (Sim.Away.full t ((algebraMap F E).mapMatrix (gramMatrix d).val)).spectral
        (AlgebraicClosure (ZMod ℓ)) τ

end

local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition
local notation "E" => QuadraticAlgebra F B.a 0

theorem UnitaryVanishing.surface {d : Fin 3 → Fˣ} {c : F}
    (h : UnitaryVanishing B.a σ) (hd : B.definite)
    (sig : Signature (B.hermitian d) σ (basis D 0) c) :
    SurfaceTheorem B d := by
  intro ℓ hl
  obtain ⟨b,v⟩ := h (quadratic_cm (fun ν => (hd ν).1)) ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st z τ ex
  obtain ⟨u,gram,_,neg,pos,other⟩ := Signature.frame sig z
  have eq : (Sim.frameForm z).val = (algebraMap F E).mapMatrix (gramMatrix u).val := by
    refine Matrix.ext fun i j => B.quad_injective ?_
    exact (Sim.frameForm_gram z i j).symm.trans ((gram i j).trans (B.quad.commutes _).symm)
  rw [eq]
  exact v t gt large ne (st.of_extensions τ ex) u neg pos other τ ex

/-- This supplies the surface hypothesis of both arithmetic theorems
for the original form, in any dimension at least three. -/
theorem UnitaryVanishing.for_form {W : Type} [AddCommGroup W] [Module D W]
    [FiniteDimensional D W] {H : Form D W} {e : W} {c : F} {m : ℕ}
    (h : UnitaryVanishing B.a σ) (hd : B.definite)
    (sig : Signature H σ e c) (norm : B.NormTheorem) (dim : 3 + m = Module.finrank D W) :
    SurfaceTheorem B (sig.diagonal m ∘ Sum.inl) :=
  h.surface hd (sig.plane norm dim)

end
end ACSP.Picard
