import ACSP.RationalPolarization
import ACSP.EndomorphismOrder
import ACSP.SymmetricBundles

/-!
# The level subgroup acts by automorphisms preserving the bundle

Use the chosen isogeny to put End(A) inside the rational matrix
algebra and pull the symmetric homomorphism back to the power of E.
In these coordinates the polarization of M is a multiple of the
trace matrix and pullback by u is conjugation by its adjoint.
-/
namespace ACSP.Hermitian.QuaternionModel.Hamilton
open Module Matrix QuaternionAlgebra
open scoped Quaternion Matrix
noncomputable section

variable {F D I J : Type} [Field F] [NumberField F] [Ring D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} (ha : B.a = -1) (hb : B.b = -1)
    [Fintype J] [DecidableEq J] (b : Basis J ℚ F)

variable [Fintype I] [DecidableEq I] {d : I → Fˣ}

open ACSP.Inversion HamiltonCurve

local notation "Mat" => Matrix (I × J) (I × J) Rational

variable {k A P Y : Type} [Field k] [CharP k 2] [AddCommGroup A] [AddCommGroup P]

/-- The inputs on line bundle classes use pullback, with A denoting
the points of the dual variety. -/
structure Bundle (O : Subring (Mat)) (P A : Type) [AddCommGroup P] [AddCommGroup A] where
  pic : PicardData P (Mat) A
  pull : Oˣ → P →+ P
  comm : ∀ u x, pic.inv (pull u x) = pull u (pic.inv x)
  polar : ∀ u x, pic.polar (pull u x) = u.val.valᴴ * pic.polar x * u.val.val

theorem preserve (S : Integrality.Order (Mat)) (L : Bundle S.O P A)
    (q : OddIsogeny k Y A) (M : P) (symm : L.pic.inv M = M) (c : ℕ)
    (pol : L.pic.polar M = (2^c : ℕ) • polarization b d)
    (Γ : Subgroup (B.hermitian d).group)
    (level : ∀ (g : Γ) (p : ℕ), p.Prime → action b ha hb d g.val ∈ S.localAt p) :
    ∃ ι : Γ →* S.Oˣ, Function.Injective ι ∧
      (∀ g, (ι g).val.val = action b ha hb d g.val) ∧ (∀ g, L.pull (ι g) M = M) := by
  let ρ := (action b ha hb d).comp Γ.subtype
  change ∀ (g : Γ) (p : ℕ), p.Prime → ρ g ∈ S.localAt p at level
  have inj : Function.Injective ρ := (faithful ha hb b d).comp Subtype.val_injective
  refine ⟨S.automorphisms ρ level, S.faithful ρ level inj, fun _ => rfl, ?_⟩
  intro g
  apply L.pic.preserve q _ (L.comm _) symm
  rw [L.polar, S.apply, pol, Matrix.mul_smul, Matrix.smul_mul]
  exact congrArg (fun X : Mat => (2^c : ℕ) • X) (invariant ha hb b g.val)

end
end ACSP.Hermitian.QuaternionModel.Hamilton
