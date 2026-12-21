import ACSP.GeometricSpectralAction
import ACSP.ArtinTowerVanishing

/-! # Generic vanishing with the geometric reciprocity convention

The spectral character attached to the normalized inducing character
is used directly. There is no extension to arbitrary Weil homomorphisms
in the vanishing hypothesis. -/
namespace ACSP.Picard.Sim.Ball
open Singular Filter CosetInduction LocalInertia Weil Generation ClassSet
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {B : LocalLevel t I → Type} [∀ U, AddCommGroup (B U)] [∀ U, Module k (B U)]
    {T : LocalTower t I k B} (P : GeometricSpectralAction t I k)
attribute [local instance] GeometricSpectralAction.ringZ

def LocalTower.geometricZero (T : LocalTower t I k B)
    (P : GeometricSpectralAction t I k) : Prop :=
  letI := Module.compHom T.Limit (P.center.act T.rep T.smooth)
  ∀ (χ : Torus ℚ_[t] I →* kˣ) (lc : IsLocallyConstant χ), RegularCharacter χ →
    (∀ α, DualRoot α → Wild.Acyclic (α.comp (torusParameter χ⁻¹))) →
    semisimpleParameter (toralImage χ⁻¹) → (Set.range (toralImage χ⁻¹)).Finite →
    (∃ w : weil t, w.val.2 = 1 ∧ toralImage χ⁻¹ w ≠ 1) →
      Subsingleton (LocalizationAt (P.value χ lc) T.Limit)

theorem LocalTower.geometricZero.generic (nt : (t:k) ≠ 0) (h : T.geometricZero P) :
    T.genericZero (P.split.parabolic nt) := by
  intro η gen ss fin ram
  have reg : RegularCharacter η⁻¹ := by
    intro g hg eq
    exact gen.2.2.1 g hg fun a b e => inv_injective (eq a b e)
  let _ := Module.compHom T.Limit (P.center.act T.rep T.smooth)
  have ii : (η⁻¹)⁻¹ = η := MonoidHom.ext fun x => inv_inv (η x)
  have eq : P.extend (toralImage η) = P.value η⁻¹ gen.1.inv := by
    simpa only [ii] using P.on_torus η⁻¹ gen.1.inv
  change Subsingleton (LocalizationAt (P.extend (toralImage η)) T.Limit)
  rw [eq]
  apply h _ gen.1.inv reg <;> rw [ii]
  · exact gen.2.2.2
  · exact ss
  · exact fin
  · exact ram

namespace DoubleCosets
variable {H R : Type} [Group H] [TopologicalSpace H] [Group R] [TopologicalSpace R]
    {ℓ : ℕ} [Fact ℓ.Prime] [Algebra (ZMod ℓ) k]
    {A : PrimeCohomology H ℓ} {e : H ≃ₜ* R × GroupAt ℚ_[t] I}

def PrimeCohomology.geometricVanishing (A : PrimeCohomology H ℓ)
    (e : H ≃ₜ* R × GroupAt ℚ_[t] I) (P : GeometricSpectralAction t I k) : Prop :=
  ∃ W : OpenSubgroup R, ∀ U : OpenSubgroup R, U ≤ W → ∀ cp : IsCompact (U : Set R),
    ((A.localTower e U cp).extend k).geometricZero P

theorem PrimeCohomology.geometricVanishing.vanishing (nt : (t:k) ≠ 0)
    (h : A.geometricVanishing e P) : A.vanishing e (P.split.parabolic nt) := by
  obtain ⟨W,v⟩ := h
  exact ⟨W,fun U hu cp => LocalTower.geometricZero.generic P nt (v U hu cp)⟩

end DoubleCosets
end
end ACSP.Picard.Sim.Ball
